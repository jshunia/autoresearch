// C++17. g++ -O3 -march=native b37.cpp -o b37
// ./b37 h37.in 11 13 17 19 < m37.txt > o37
// Zech log finite fields with primitive generators verified by full cycles.
// Matrix stream header: nq 2 q1 ... qk. Blocks to EOF: id,dimension,
// then T_2, then three matrices per q_i. Each row has norm+1 packed entries
// 21*column+exponent; zero-based columns, -1 is a missing entry.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <set>
using namespace std;
using Row=vector<int>; using Mat=vector<Row>; using V3=array<int,3>;
using Z3=array<long long,3>;
int p,n;
int red(long long x){int v=x%p;return v<0?v+p:v;}
Row zech,sc,mu;
inline int mul(int x,int y){if(!x||!y)return 0;int u=x+y-1;return u>n?u-n:u;}
inline int neg(int x){if(!x)return 0;return x<=n/2?x+n/2:x-n/2;}
inline int add(int x,int y){if(!x)return y;if(!y)return x;int d=x-y;return mul(y,zech[d<0?d+n:d]);}
inline int inv(int x){assert(x);return x==1?1:n+2-x;}
void field(int a){
 p=a;int h=6,i,j,k=0;
 if(p==11){i=5;j=2;k=1;}
 else if(p==13){h=2;i=2;j=4;}
 else if(p==17){i=3;j=8;}
 else if(p==19){i=5;j=2;}
 else abort();
 int N=1;for(int u=0;u<h;u++)N*=p;n=N-1;
 Row L(N);zech.assign(n,0);int x=1;
 auto nxt=[&](int t){int m=N/p,v=t/m,y=(t%m)*p;
 if(h>2){int c=(y/(p*p))%p;y+=(((c+k*v)%p)-c)*p*p;}
 int b=y/p%p;return y+(((b+j*v)%p)-b)*p+i*v%p;};
 for(int e=1;e<=n;e++){assert(x>0&&!L[x]);L[x]=e;x=nxt(x);}
 assert(x==1);
 for(int r=1;r<=n;r++)zech[L[r]-1]=L[r%p==p-1?r-p+1:r+1];
 sc=Row(L.begin(),L.begin()+p);
 for(int u=0;u<p;u++)for(int v=0;v<p;v++){
  assert(add(sc[u],sc[v])==sc[(u+v)%p]);assert(mul(sc[u],sc[v])==sc[u*v%p]);
 }
 assert(neg(1)==sc[p-1]);
 mu.resize(21);for(int e=0;e<21;e++)mu[e]=1+e*(n/21);
 cerr<<"field "<<p<<"^"<<h<<" ready"<<endl;
}
struct Basis{Mat N; Row F;int dim()const{return F.size();}};
Basis eigen(Mat M,int t){
 int d=M.size(),r=0;assert(d);
 for(int i=0;i<d;i++)M[i][i]=add(M[i][i],neg(sc[red(t)]));
 Row piv,F;
 for(int j=0;j<d;j++){
  int u=r;while(u<d&&!M[u][j])u++;
  if(u==d){F.push_back(j);continue;}
  swap(M[r],M[u]);auto&B=M[r++];piv.push_back(j);int w=inv(B[j]);
  for(int k=j;k<d;k++)B[k]=mul(w,B[k]);
  for(int i=r;i<d;i++){auto&A=M[i];int v=neg(A[j]);if(!v)continue;
   for(int k=j;k<d;k++)A[k]=add(A[k],mul(v,B[k]));}
 }
 Mat R(d,Row(F.size()));
 for(int i=0;i<(int)F.size();i++)R[F[i]][i]=1;
 for(int i=r-1;i>=0;i--){int b=piv[i];auto&A=M[i];
  for(int j=b+1;j<d;j++)if(A[j])for(int k=0;k<(int)F.size();k++)
    R[b][k]=add(R[b][k],mul(neg(A[j]),R[j][k]));}
 return {move(R),move(F)};
}
Mat mult(const Mat&A,const Mat&B){
 int d=B.at(0).size(); Mat C(A.size(),Row(d));
 for(int i=0;i<(int)A.size();i++)for(int j=0;j<(int)A[i].size();j++)if(A[i][j])
  for(int k=0;k<d;k++)C[i][k]=add(C[i][k],mul(A[i][j],B[j][k]));
 return C;
}
Mat plus3(Mat A,const Mat&B,const Mat&C){
 for(int i=0;i<(int)A.size();i++)for(int j=0;j<(int)A[i].size();j++)
  A[i][j]=add(A[i][j],add(B[i][j],C[i][j]));
 return A;
}
Mat coords(const Mat&W,const Basis&U){
 Mat H;for(int i:U.F)H.push_back(W[i]);assert(mult(U.N,H)==W);return H;
}
Mat rest(const Mat&M,const Basis&U){return coords(mult(M,U.N),U);}
Basis compose(const Basis&U,const Basis&V){
 Row F;for(int i:V.F)F.push_back(U.F[i]);return {mult(U.N,V.N),move(F)};
}
Mat hecke(const Mat&A,const Basis&U){
 int d=U.dim(); Mat B(A.size(),Row(d));
 for(int i=0;i<(int)A.size();i++)for(int r:A[i])if(r>=0){
  auto&v=U.N[r/21];int c=mu[r%21];
  for(int k=0;k<d;k++)B[i][k]=add(B[i][k],mul(c,v[k]));}
 return coords(B,U);
}
struct State{Basis U;Row hist;};
void refine(vector<State>&V,int q,const vector<Mat>&T,const vector<Z3>&opts){
 if(q==p){for(auto&s:V)for(int k=0;k<3;k++)s.hist.push_back(-1);return;}
 map<int,map<int,set<int>>> P;
 for(auto [a,b,c]:opts)P[red(a)][red(b)].insert(red(c));
 vector<State> out;
 for(auto&st:V){
  auto&U=st.U;
  Mat A=hecke(T[0],U),B=hecke(T[1],U),C=hecke(T[2],U);
  assert(mult(A,B)==mult(B,A)&&mult(B,C)==mult(C,B)&&mult(A,C)==mult(C,A));
  A=mult(A,A);B=mult(B,B);C=mult(C,C);
  Mat AB=mult(A,B),S=plus3(A,B,C),D=plus3(AB,mult(B,C),mult(A,C)),N=mult(AB,C);
  for(auto&[a,m]:P){
   auto W=eigen(S,a);if(!W.dim())continue;
   auto E=rest(D,W);
   for(auto&[b,l]:m){
    auto X=compose(W,eigen(E,b));if(!X.dim())continue;
    auto H=rest(N,X);
    for(int c:l){auto Y=eigen(H,c);if(!Y.dim())continue;
     auto h=st.hist;h.insert(h.end(),{a,b,c});out.push_back({compose(U,compose(X,Y)),move(h)});
    }
   }
  }
 }
 V.swap(out);
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);assert(argc>=3);
 ifstream A(argv[1]);int nq,tmp;A>>nq;cin>>tmp;assert(A&&cin&&nq==tmp&&nq>0);
 Row Q(nq);for(int&q:Q){A>>q;cin>>tmp;assert(A&&cin&&tmp==q);}assert(Q[0]==2);
 map<int,vector<Z3>> raw;
 for(int q:Q)if(q!=2){int v,k;A>>v>>k;assert(A&&q==v&&k>0);
  for(int i=0;i<k;i++){long long x,y,z;A>>x>>y>>z;assert(A);raw[v].push_back({x,y,z});}}
 // cache the matrix stream once to avoid rebuilding the finite field per block
 struct Block{int id,d;map<int,vector<Mat>> mm;};vector<Block> all;
 int id,d;
 while(cin>>id){cin>>d;assert(cin&&d>0);
  Block b{id,d,{}};
  for(int q:Q)for(int k=0;k<(q==2?1:3);k++){
   Mat M(d,Row(q==2?9:q+1));
   for(auto&row:M)for(int&x:row){cin>>x;assert(cin&&x>=-1&&x<d*21);}
   b.mm[q].push_back(move(M));}
  all.push_back(move(b));}
 assert(cin.eof()&&!all.empty());
 for(int a=2;a<argc;a++){
  field(atoi(argv[a]));
  for(auto&b:all){
   Mat H(b.d,Row(b.d));
   for(int i=0;i<b.d;i++)for(int x:b.mm[2][0][i])if(x>=0)
     H[i][x/21]=add(H[i][x/21],mu[x%21]);
   vector<State> V;
   for(int e:{0,5,-5,9,-9}){
    auto U=eigen(H,e);if(U.dim())V.push_back({move(U),{e}});
   }
   cerr<<p<<" block "<<b.id<<" size "<<b.d<<": "<<V.size();
   for(int q:Q)if(q!=2&&!V.empty()){
    if(q==p){for(auto& st:V)st.hist.insert(st.hist.end(),{-1,-1,-1});continue;} refine(V,q,b.mm[q],raw[q]);cerr<<" "<<q<<"/"<<V.size();}
   cerr<<endl;
   for(auto&s:V){
    cout<<p<<" "<<b.id<<" "<<s.U.dim();for(int x:s.hist)cout<<" "<<x;cout<<endl;
   }
  }
 }
}

