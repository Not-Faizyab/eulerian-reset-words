// Exhaustive search over all Eulerian automata with two letters and n <= 10 states.
// Build:  g++ -O3 -march=native -pthread -o exhaustive exhaustive.cpp
// Usage:  ./exhaustive n [threshold] [plain]
//         prints the largest reset thresholds and the automata that reach them
//
// An automaton is a pair (a,b) of maps such that every state has exactly two incoming arrows.  If it has a reset word, then its graph
// is connected, and a connected graph with as many incoming as outgoing arrows at every state is strongly connected.  So the
// synchronizing automata that we find here are exactly the synchronizing Eulerian automata with two letters.
//
// We need every automaton only up to renaming the states and exchanging the letters.  The program uses three reductions:
//  (1) a runs through one representative of every class of maps up to renaming the states;
//  (2) if two states have the same image and no preimage under a, then exchanging them does not change a, and we keep b only if
//      this exchange does not make b lexicographically smaller;
//  (3) we keep the pair only if b does not have a smaller invariant than a (number of fixed points, then number of 2-cycles).
// With the word "plain" none of them is used.  This is slow, but it tests the reductions for small n.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned U;
static int n;
// canonical form of a map up to renaming the states
static string canon(const vector<int>&a){
  vector<int> onc(n,0); for(int i=0;i<n;i++){int x=i;for(int k=0;k<n;k++)x=a[x];onc[x]=1;}
  vector<vector<int>> ch(n); for(int i=0;i<n;i++) if(!onc[i]) ch[a[i]].push_back(i);
  function<string(int)> T=[&](int v){vector<string>s;for(int c:ch[v])s.push_back(T(c));sort(s.begin(),s.end());string r="(";for(auto&x:s)r+=x;return r+")";};
  vector<string> cs; vector<int> seen(n,0);
  for(int i=0;i<n;i++) if(onc[i]&&!seen[i]){vector<string>c;int x=i;while(!seen[x]){seen[x]=1;c.push_back(T(x));x=a[x];}
    string best;for(size_t k=0;k<c.size();k++){string s;for(size_t m=0;m<c.size();m++)s+=c[(k+m)%c.size()];if(best.empty()||s<best)best=s;}cs.push_back("["+best+"]");}
  sort(cs.begin(),cs.end()); string r; for(auto&x:cs)r+=x; return r;}
int main(int argc,char**argv){
  n=argc>1?atoi(argv[1]):6; int keep=argc>2?atoi(argv[2]):(n*n-14)/2; const bool plain=argc>3; if(n<2||n>10)return 1;
  const U full=(1u<<n)-1; set<string> seen; vector<vector<int>> as; vector<int> a(n),deg(n,0);
  function<void(int,int)> go=[&](int i,int used){ if(i==n){if(plain||seen.insert(canon(a)).second)as.push_back(a);return;}
    int u=plain?n:max(used,i+1);for(int x=0;x<min(n,u+1);x++)if(deg[x]<2){deg[x]++;a[i]=x;go(i+1,max(u,x+1));deg[x]--;}};
  go(0,0);
  atomic<int> next(0); atomic<long> tot(0),sync(0); mutex mu; map<int,set<vector<int>>> res; atomic<int> best(0);
  auto t0=chrono::steady_clock::now();
  auto invariant=[&](const vector<int>&f){int one=0,two=0;for(int x=0;x<n;x++){one+=f[x]==x;two+=f[x]!=x&&f[f[x]]==x;}return 16*one+two;};
  // does exchanging the states x and y make b lexicographically smaller?
  auto smaller=[&](const vector<int>&b,int x,int y){for(int i=0;i<n;i++){int v=b[i==x?y:i==y?x:i];v=v==x?y:v==y?x:v;if(v!=b[i])return v<b[i];}return false;};
  auto work=[&]{ vector<int> st(1u<<n,0),dist(1u<<n),q(1u<<n); int stamp=0; long loc=0,ls=0; int i;
    while((i=next++)<(int)as.size()){ auto A=as[i]; vector<int> d(n,0); for(int x:A)d[x]++;
      vector<int> b; for(int x=0;x<n;x++)for(int k=d[x];k<2;k++)b.push_back(x);
      if((int)set<int>(b.begin(),b.end()).size()==n) continue;               // both letters permutations: no reset word
      vector<pair<int,int>> tw;                                              // same image and no preimage under a
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x]==A[y]&&d[x]==0&&d[y]==0)tw.push_back({x,y});
      const int inva=invariant(A);
      auto table=[&](const vector<int>&f,U t[2][32]){for(int h=0;h<2;h++)for(int v=0;v<32;v++){U r=0;for(int k=0;k<5;k++)if((v>>k&1)&&5*h+k<n)r|=1u<<f[5*h+k];t[h][v]=r;}};
      U ia[2][32],ib[2][32]; table(A,ia);
      do{ if(!plain){bool skip=invariant(b)<inva;for(auto&p:tw)if(!skip&&smaller(b,p.first,p.second))skip=true;if(skip)continue;} loc++; table(b,ib);
        ++stamp;int h=0,t=0,ans=-1;q[t++]=full;st[full]=stamp;dist[full]=0;
        while(h<t&&ans<0){U s=q[h++];for(int l=0;l<2;l++){U r=l?(ib[0][s&31]|ib[1][s>>5]):(ia[0][s&31]|ia[1][s>>5]);
          if(st[r]!=stamp){st[r]=stamp;dist[r]=dist[s]+1;if(!(r&(r-1))){ans=dist[r];break;}q[t++]=r;}}}
        if(ans<0) continue;
        ls++;
        int o1=best.load();while(ans>o1&&!best.compare_exchange_weak(o1,ans));
        if(ans>=keep){ // canonical code: number the states in the order of a breadth-first walk, from every start and for both orders of the letters
          vector<int> bc;for(int sw=0;sw<2;sw++)for(int s=0;s<n;s++){const auto&x=sw?b:A;const auto&y=sw?A:b;vector<int>id(n,-1),o;id[s]=0;o.push_back(s);vector<int>code;
            for(size_t k=0;k<o.size();k++)for(int z:{x[o[k]],y[o[k]]}){if(id[z]<0){id[z]=o.size();o.push_back(z);}code.push_back(id[z]);}
            if((int)o.size()==n&&(bc.empty()||code<bc))bc=code;}
          lock_guard<mutex>g(mu);res[ans].insert(bc);}
      }while(next_permutation(b.begin(),b.end()));}
    tot+=loc;sync+=ls;};
  vector<thread> th; for(int i=0;i<4;i++)th.emplace_back(work); for(auto&x:th)x.join();
  printf("n=%d: %zu maps for the first letter, %ld pairs of letters, %ld synchronizing, %.0f s\nlargest reset threshold: %d\n",n,as.size(),tot.load(),sync.load(),
    chrono::duration<double>(chrono::steady_clock::now()-t0).count(),best.load());
  for(auto it=res.rbegin();it!=res.rend();++it){printf("  %d is reached by %zu automata (up to renaming states and exchanging the letters):",it->first,it->second.size());
    int k=0;for(auto&c:it->second){if(k++>=3)break;printf(" [");for(int i=0;i<n;i++)printf("%d",c[2*i]);printf(" ");for(int i=0;i<n;i++)printf("%d",c[2*i+1]);printf("]");}puts("");}
}
