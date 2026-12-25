"""Checks the recurrence (3), Lemma 10 (increments and signs) and the odd-case table of the paper, exactly."""
from math import gcd
def go(n,m):
    N=2*n; a=lambda z:min(z%N,-z%N); x=y=1; V=1
    for k in range(n-2,0,-1):
        j=m*k%n; j=j if 2*j<=n else j-n
        X=1+min(x+a(2*m+1),y+a(2*m),x+a(2*j),y+a(2*j-1)); Y=1+min(x+a(2*m+2),y+a(2*m+1),x+a(2*j-1),y+a(2*j-2))
        inc=min(X,Y)-V; s=X-Y
        if n>=2*m+2:
            if 1<=j<=m: e=(2*j,1)
            elif j>m: e=(2*m+2,0 if j==m+1 else -1)
            elif -j<m: e=(-2*j+2,-1)
            else: assert -j>m; e=(2*m+2,-1)
            assert not(j==1 and k==n-2); e=(e[0]-(j==1)-(k==n-2),e[1])
        else:
            e=((1 if k==n-2 else n-k) if k%2 else k+2, 1 if k%2 else -1)
        assert (inc,s)==e,(n,m,k,inc,s,e)
        x,y=X,Y; V=min(x,y)
    assert V==2*m*(n-2-m)+2*n-5+(n==2*m+1); return V
c=0
for n in range(4,121):
    for m in range(1,(n-1)//2+1):
        if gcd(n,m)==1: go(n,m); c+=1
print("recurrence, Lemma 10 and odd case verified for",c,"pairs (n,m), n<=120")
