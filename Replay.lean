import Lean.Util.CollectAxioms
import Lean.AddDecl
import Exact

/- Replay the dependencies of all three statements in a fresh kernel.
   Use the kernel API directly so private names in distinct modules
   retain their full identity. No elaborator declarations are installed
   in the destination environment. -/
open Lean

namespace ProofCheck

structure Progress where
  kernel : Kernel.Environment
  seen : NameSet := {}
  axioms : Array Name := #[]
  theorems : Nat := 0

abbrev CheckM := ReaderT Kernel.Environment (StateRefT Progress IO)

def lookup (n : Name) : CheckM ConstantInfo := do
  let some c := (← read).find? n | throw <| IO.userError s!"Missing {n}"
  return c

def submit (n : Name) (decl : Declaration) : CheckM Unit := do
  let s ← get
  match s.kernel.addDeclCore 0 decl none with
  | .ok k => set { s with kernel := k }
  | .error e => throw <| IO.userError s!"Kernel rejected {n}: {← e.toMessageData {} |>.toString}"

partial def visit (n : Name) : CheckM Unit := do
  if (← get).seen.contains n then return
  let c ← lookup n
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsafe or partial dependency {n}"
  modify fun s => { s with seen := s.seen.insert n }
  for name in c.getUsedConstantsAsSet do visit name
  if ((← get).kernel.find? n).isSome then return
  match c with
  | .axiomInfo a =>
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unapproved axiom {n}"
    submit n (.axiomDecl a)
    modify fun s => { s with axioms := s.axioms.push n }
  | .defnInfo d => submit n (.defnDecl d)
  | .thmInfo t =>
    submit n (.thmDecl t)
    modify fun s => { s with theorems := s.theorems + 1 }
  | .opaqueInfo o => submit n (.opaqueDecl o)
  | .quotInfo _ => submit n .quotDecl
  | .ctorInfo a => visit a.induct
  | .recInfo a => a.all.forM visit
  | .inductInfo a =>
    let mut block := #[]
    for name in a.all do
      let .inductInfo i ← lookup name | throw <| IO.userError s!"Invalid inductive {name}"
      modify fun s => { s with seen := s.seen.insert name }
      for dep in i.type.getUsedConstants do visit dep
      let mut constructors := #[]
      for ctor in i.ctors do
        visit ctor
        let ci ← lookup ctor
        for dep in ci.type.getUsedConstants do visit dep
        constructors := constructors.push ({ name := ctor, type := ci.type } : Constructor)
      block := block.push ({ name, type := i.type, ctors := constructors.toList } : InductiveType)
    if ((← get).kernel.find? n).isNone then
      submit n (.inductDecl a.levelParams a.numParams block.toList false)

def verify (roots : Array Name) : CheckM Unit := do
  roots.forM visit
  let k := (← get).kernel
  for n in (← get).seen do
    let some c := k.find? n | throw <| IO.userError s!"Missing replayed declaration {n}"
    let src ← lookup n
    unless c.type == src.type do throw <| IO.userError s!"Different type for {n}"
    match c, src with
    | .ctorInfo x, .ctorInfo y => unless x == y do throw <| IO.userError s!"Constructor {n}"
    | .recInfo x, .recInfo y => unless x == y do throw <| IO.userError s!"Recursor {n}"
    | _, _ => pure ()
  for n in roots do
    unless (k.find? n).any (·.isTheorem) do throw <| IO.userError s!"Missing theorem {n}"

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let roots := #[`BLBC.big_line_big_clique, `BLBC.explicit_statement, `plane_visibility]
  let empty ← mkEmptyEnvironment 0
  let source := (← getEnv).toKernelEnv
  let (_, s) ← ((verify roots).run source).run { kernel := empty.toKernelEnv }
  unless s.axioms.size == 3 do throwError "Unexpected axiom count"
  let (_, deps) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  for n in deps.visited do
    unless s.seen.contains n do throwError "Dependency not replayed {n}"
  -- Negative control. The same API must reject a proof of True substituted
  -- for the proof of the independently stated plane theorem.
  let some (.thmInfo t) := s.kernel.find? `plane_visibility | throwError "Missing target"
  let bogus := Declaration.thmDecl { t with name := `ProofCheck.negativeControl, value := mkConst `True.intro }
  match s.kernel.addDeclCore 0 bogus none with
  | .error (.declTypeMismatch ..) => logInfo "NEGATIVE_CONTROL_PASS declTypeMismatch"
  | _ => throwError "Expected rejection for the wrong proof term"
  logInfo m!"REPLAY_PASS roots={roots}, declarations={s.seen.toList.length}, theorems={s.theorems}, axioms={s.axioms}"

end ProofCheck

#print propext
#print Classical.choice
#print Quot.sound
