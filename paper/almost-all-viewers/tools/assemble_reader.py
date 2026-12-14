"""Assemble the twelve papers without collisions between LaTeX named destinations."""
from pathlib import Path
import fitz
root = Path(__file__).resolve().parent.parent
build = root / 'build'
chapters = [
 ('all-sizes','几乎每个外点都能看见任意固定大小的岛'),
 ('almost-all-viewers','几乎每个点能看见多少座岛'),
 ('sparse-pairs','避开稀疏点对的可见岛'),
 ('rank-product','A product limit for two projection ranks'),
 ('two-pivots','两个外点的斜率排序'),
 ('four-points','几乎每个外点都能看见四点岛'),
 ('stationary-flex','例外点与平稳直线族的变形'),
 ('coefficients','遮挡比与三维方向'),
 ('paired-arcs','两段凸链之间的不交岛'),
 ('edge-peeling','避开禁用点的不交岛'),
 ('ray-layers','相邻射线在多层截取下的次序'),
 ('positive-density','正比例例外点与投影的原子'),
]
out = fitz.open()
with fitz.open(build/'reader-index.pdf') as guide:
    assert guide.page_count == 1
    out.insert_pdf(guide)
toc = [[1,'导读与目录',1]]
starts = {}
expected = []
def connect(p,rect,page,y=0):
    p.insert_link({'kind':fitz.LINK_GOTO,'page':page,'to':fitz.Point(0,y),'from':rect})
    expected.append((p.number,page,round(y,1)))
for i,(file,title) in enumerate(chapters,1):
    path = root / (file+'.pdf')
    off = out.page_count
    starts[file]=off
    toc.append([1,f'{i:02}   {title}',off+1])
    with fitz.open(path) as d:
        out.insert_pdf(d,links=False,annots=False,widgets=False)
        print(file,off+1,out.page_count)
        for level,heading,page in d.get_toc():
            toc.append([level+1,heading,off+page])
        for p in d:
            op=out[off+p.number]
            for link in p.get_links():
                kind=link['kind']
                if kind==fitz.LINK_URI:
                    op.insert_link({'kind':kind,'from':link['from'],'uri':link['uri']})
                elif kind in (fitz.LINK_NAMED,fitz.LINK_GOTO):
                    dest=link['page']
                    assert 0<=dest<len(d),link
                    y=link['to'].y
                    if kind==fitz.LINK_NAMED:
                        y=d[dest].rect.height-y
                    connect(op,link['from'],off+dest,max(0,y-32))
                else:
                    raise ValueError(link)
        if i==1:
            toc.append([2,'证明依赖与文献',off+len(d)])
for i,(file,title) in enumerate(chapters,1):
    page=out[0]
    hits=page.search_for(title)
    assert len(hits)==1,(title,hits)
    r=hits[0]
    connect(page,fitz.Rect(65,r.y0-3,530,r.y1+3),starts[file])
for i,(file,title) in enumerate(chapters,1):
    src=starts[file]
    end = starts[chapters[i][0]] if i<len(chapters) else len(out)
    for j in range(src,end):
        page=out[j]
        for name,first in starts.items():
            if first!=src:
                for rect in page.search_for(name+'.pdf'):
                    connect(page,rect,first)
        if j==src:
            connect(page,fitz.Rect(0,0,595,24),0)
out.set_toc(toc,collapse=1)
out.set_metadata({'title':'从一个外点到几乎每个外点 · 证明合订本','subject':'大直线或大可见团猜想'})
out.save(build/'viewer-proofs.pdf',garbage=3,deflate=True)
out.close()
with fitz.open(build/'viewer-proofs.pdf') as test:
    assert test.get_toc()==toc
    actual=[(p.number,x['page'],round(x['to'].y,1)) for p in test for x in p.get_links() if x['kind']==fitz.LINK_GOTO]
    urls=[x['uri'] for p in test for x in p.get_links() if x['kind']==fitz.LINK_URI]
    print('pages, bookmarks, internal, external',len(test),len(toc),len(actual),len(urls))
    assert len(expected)==len(actual)
    for x,y in zip(sorted(actual),sorted(expected)):
        assert x[:2]==y[:2] and abs(x[2]-y[2])<.2,(x,y)
    assert [link['page'] for link in test[0].get_links()]==list(starts.values())
    assert not [p.number+1 for p in test if '??' in p.get_text()]
    assert all(len(p.get_text())>80 for p in test)
    print('Navigation and text checks OK')
