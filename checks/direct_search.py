"""Independent check of the definitions used in the Lean file and in the paper.
B(n,g): c(y)=1-y except c(0)=0 ; d(y)=(1-g)-y except d(1-g)=1 (mod n). Plain breadth-first search over subsets."""
from math import gcd
def reset(c,d,n):
    full=(1<<n)-1; seen={full}; cur=[full]; t=0
    while cur:
        t+=1; nx=[]
        for S in cur:
            els=[i for i in range(n) if S>>i&1]
            for f in (c,d):
                R=0
                for i in els: R|=1<<f[i]
                if R not in seen:
                    if R&(R-1)==0: return t
                    seen.add(R); nx.append(R)
        cur=nx
def eulerian(c,d,n):
    if sorted(c+d)!=sorted(list(range(n))*2): return False
    for s in range(n):
        r={s}; st=[s]
        while st:
            x=st.pop()
            for y in (c[x],d[x]):
                if y not in r: r.add(y); st.append(y)
        if len(r)<n: return False
    return True
def B(n,g):
    b=(1-g)%n
    return [0 if y==0 else (1-y)%n for y in range(n)],[1 if y==b else (b-y)%n for y in range(n)]
if __name__=="__main__":
    for n in range(5,16,2):   # Lean definition, literally
        c=[0 if y<=1 else n+1-y for y in range(n)]; d=[1 if y+1==n else n-1-y for y in range(n)]
        assert (c,d)==B(n,2) and eulerian(c,d,n); r=reset(c,d,n); assert 2*r+5==n*n; print("n",n,"reset",r,"ok")
    cnt=0
    for n in range(4,14):
        for m in range(1,(n-1)//2+1):
            if gcd(m,n)>1: continue
            g=(-pow(m,-1,n))%n; c,d=B(n,g); assert eulerian(c,d,n)
            assert reset(c,d,n)==2*m*(n-2-m)+2*n-5+(n==2*m+1),(n,m); cnt+=1
    print("general formula by direct search:",cnt,"machines, n<=13")
    a,b=[0,1,3,4,3,2],[1,2,0,5,4,5]   # the 6-state example in the paper
    assert eulerian(a,b,6) and reset(a,b,6)==14; print("6-state example: reset 14 ok")
