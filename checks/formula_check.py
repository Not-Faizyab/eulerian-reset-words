# general family: site model, gcd(m,n)=1, 1<=m<=(n-2)/2. R jumps by -m, L by +m; L=R+mk.
# exact check of F_k(t)=min(x+|t|, y+|t-1|, x+|t-2j-1|, y+|t-2j|), and V_1 = 2m(n-2-m)+2n-5
from math import gcd
def run(n,m):
    N=2*n; cd=lambda a:min(a%N,(-a)%N)
    def F(k,t,X):
        if k==n: return 0
        x,y=X[k]; j=m*k%n
        return min(x+cd(t),y+cd(t-1),x+cd(t-2*j-1),y+cd(t-2*j))
    X={n-1:(1,1)}
    for k in range(n-2,0,-1):
        X[k]=(1+F(k+1,2*m+1,X),1+F(k+1,2*m+2,X))
        x,y=X[k]; V=min(x,y); Vp=min(X[k+1]); j=m*k%n; sj=j if 2*j<=n else j-n
        # predicted increments
        if 1<=sj<=m: inc=2*sj
        elif sj>m: inc=2*m+2
        elif -sj<m: inc=2*(-sj)+2
        else: inc=2*m+2
        if sj==1: inc-=1
        if k==n-2: inc-=1
        assert V==Vp+inc,(n,m,k,sj,V-Vp,inc)
    for k in range(1,n):
        j=m*k%n
        for t in range(N):
            best=None; site=t//2
            for s in (1,-1):
                k2=k; t2=t+s
                if site==0: k2,t2=(k+1,t+s+2*m) if s==1 else (k-1,t+s-2*m)
                elif site==j: k2=k+1 if s==-1 else k-1
                if k2==0: continue
                f=F(k2,t2,X); assert f>=F(k,t,X)-1,(n,m,k,t,s)
                best=f if best is None else min(best,f)
            assert best==F(k,t,X)-1,(n,m,k,t)
    v=min(F(1,t,X) for t in range(0,N,2)); assert v==min(X[1])==2*m*(n-2-m)+2*n-5; return v
c=0
for n in range(4,42):
    for m in range(1,(n-2)//2+1):
        if gcd(n,m)==1: run(n,m); c+=1
print("general formula and potential verified for",c,"pairs (n,m), n<=41")
