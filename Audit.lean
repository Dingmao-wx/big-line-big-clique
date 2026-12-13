import BLBC
import Lean.Util.CollectAxioms

/- Check the transitive dependencies of every safe declaration contributed by a
   BLBC module, including private constants. The whitelist is intentionally
   fixed. Imported library declarations are visited through the proof terms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut n : Nat := 0
  for (i, md) in env.header.moduleData.toList.zipIdx.map Prod.swap do
    let modName := env.header.moduleNames[i]!
    if (`BLBC).isPrefixOf modName then
      let mut count : Nat := 0
      for c in md.constants do
        unless c.isUnsafe do
          roots := roots.push c.name
        if c.isTheorem then
          count := count + 1
          n := n+1
      logInfo m!"{modName} declarations={md.constants.size}, kernel theorems (including generated)={count}"
  if roots.isEmpty then throwError "No BLBC modules loaded"
  let act := roots.forM fun name => CollectAxioms.collect name
  let (_, s) := ((act.run env).run {})
  for a in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unapproved axiom {a}"
  logInfo m!"AUDIT_PASS roots={roots.size}, theorem declarations including generated={n}, axioms={s.axioms}"

#print BLBC.Conjecture
#print BLBC.Threshold
#print BLBC.BigLine
#print BLBC.Clique
#print BLBC.Sees
#check BLBC.exterior_blocks
#check BLBC.threshold_three
#check BLBC.threshold_small_line
#check BLBC.Incidence.eventually_largest_atoms_of_overlap_tendsto_one
#check BLBC.no_regular_stable_family

#print BLBC.FrameClass
#print BLBC.OrderedWindows
#check BLBC.no_frame
#print axioms BLBC.no_frame

#print BLBC.Sample
#print BLBC.FiniteOrders
#check BLBC.no_sample
#print axioms BLBC.no_sample

#check BLBC.vertical_bound
#print axioms BLBC.vertical_bound

#print BLBC.EndBound
#check BLBC.conjecture_of_end_bound
#print axioms BLBC.conjecture_of_end_bound
#check BLBC.dense_triples
#print axioms BLBC.dense_triples
#check BLBC.mixed_squash
#check BLBC.tilt_mass

#print BLBC.NoSpread
#print BLBC.MixedFree
#print BLBC.ThreeGroups
#check BLBC.conjecture_of_three_lemmas
#print axioms BLBC.conjecture_of_three_lemmas

#check BLBC.three_groups
#print axioms BLBC.three_groups
#check BLBC.conjecture_of_two_lemmas
#print axioms BLBC.conjecture_of_two_lemmas

#check BLBC.mixed_free
#print axioms BLBC.mixed_free
#check BLBC.conjecture_of_no_spread
#print axioms BLBC.conjecture_of_no_spread

#print BLBC.BigClique
#print openSegment
#check BLBC.conjecture_of_flat
#check BLBC.make_stripes
#check BLBC.prove_stretch
#check BLBC.no_stretch

example : BLBC.Conjecture := BLBC.big_line_big_clique
#print BLBC.big_line_big_clique
#print axioms BLBC.big_line_big_clique
#print BLBC.explicit_statement
#print axioms BLBC.explicit_statement

