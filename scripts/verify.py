"""Independent Python verification using BFS on adjacency lists (unordered pairs)."""
import collections, hashlib, json, sys
from pathlib import Path
def check(path):
    row=json.loads(path.read_text())
    n=row['n']
    a=row['adj']
    assert len(a)==n and 43<=n<=60
    assert all(len(r)==len(set(r))==4 for r in a)
    for i,r in enumerate(a):
        for j in r:
            assert type(j)==int and 0<=j<n and j!=i and i in a[j]
    hist=collections.Counter()
    girth=n+1
    for s in range(n):
        d={s:0}
        parent={s:None}
        todo=[s]
        for i in todo:
            for j in a[i]:
                if j not in d:
                    d[j]=d[i]+1
                    parent[j]=i
                    todo.append(j)
                elif parent[i]!=j:
                    girth=min(girth,d[i]+d[j]+1)
        assert len(d)==n
        hist.update(d[i] for i in range(s))
    assert sum(hist.values())==n*(n-1)//2 and hist[1]==2*n==row['m']
    assert girth==row['girth']
    tri=sum(len(set(a[i])&set(a[j])) for i in range(n) for j in a[i])//6
    counts=[len(set(a[i])&set(a[j])) for i in range(n) for j in range(i)]
    quad=sum(k*(k-1)//2 for k in counts)//2
    assert (tri,quad)==(row['c3_count'],row['c4_count'])
    w=sum(k*v for k,v in hist.items())
    b=3*n*(n-1)//2-10*n
    assert w==row['W'] and w-b==row['delta'] and b==row['B4']
    assert hist[2]==row['p2'] and max(hist)==row['diameter']
    assert sum((k-3)*v for k,v in hist.items() if k>3)==row['d4_plus_excess']
    cut=b+2*n-(65 if n>=46 else 66)
    return dict(n=n,source=path.name,W=w,B4=b,delta=w-b,admissible=cut,hit=w<=cut,
                histogram={str(k):v for k,v in sorted(hist.items())},adj=a,
                sha256=hashlib.sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest())
def main():
    base=Path('receipts')
    paths=sorted(p for p in base.glob('*.json') if p.name!='kst_hits.json')
    best={}
    for p in paths:
        g=check(p)
        n=g['n']
        if n not in best or g['W']<best[n]['W']:best[n]=g
    assert set(best)==set(range(45,61))
    results=[best[n] for n in sorted(best)]
    for g in results:
        print(g['n'],g['W'],g['delta'],g['admissible'],g['hit'],g['histogram'],g['source'])
    out=base/'kst_hits.json'
    data={'results':results}
    if '--write' in sys.argv:out.write_text(json.dumps(data,indent=1)+'\n')
    assert json.loads(out.read_text())==data
    print('PASS',len(paths),'inputs')
if __name__=='__main__':main()
