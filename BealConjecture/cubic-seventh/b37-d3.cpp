// Exact Brandt neighbours for the cubic field, algebra ramified at 3 and infinity.
// Preprocessor: output representatives (scaled integral) for each source class 0,1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using K=array<int,3>;using E=array<K,2>;using B=array<E,2>;using M=array<K,4>;using Row=vector<long long>;
const K z={0,0,0},one={1,0,0},theta={0,1,0};
K add(K a,K b){return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
K sc(int k,K a){return {k*a[0],k*a[1],k*a[2]};}
K sub(K a,K b){return add(a,sc(-1,b));}
K mul(K a,K b){array<int,5> c{};for(int i=0;i<3;i++)for(int j=0;j<3;j++)c[i+j]+=a[i]*b[j];for(int i:{4,3}){c[i-1]-=c[i];c[i-2]+=2*c[i];c[i-3]+=c[i];}return {c[0],c[1],c[2]};}
int tr(K a){return 3*a[0]-a[1]+5*a[2];}
int ip(K a,K b){return tr(mul(a,b));}
int sym2(K a){int h=tr(a);return (h*h-tr(mul(a,a)))/2;}
int norm(K a){int h=tr(a),s=sym2(a);return tr(add(sub(mul(mul(a,a),a),sc(h,mul(a,a))),sc(s,a)))/3;}
int red(int a,int m){int t=a%m;return t<0?t+m:t;}
K rk(K a,int m){return {red(a[0],m),red(a[1],m),red(a[2],m)};}
K cf(int a){return {a,0,0};}
K divk(K a,int s){for(int&x:a){assert(x%s==0);x/=s;}return a;}
E ea(E a,E b){return {add(a[0],b[0]),add(a[1],b[1])};}
E esc(int u,E a){return {sc(u,a[0]),sc(u,a[1])};}
E ec(E a){return {sub(a[0],a[1]),sc(-1,a[1])};}
E em(E a,E b){
 return {sub(mul(a[0],b[0]),mul(a[1],b[1])),sub(add(mul(a[0],b[1]),mul(a[1],b[0])),mul(a[1],b[1]))};
}
K en(E a){auto b=em(a,ec(a));assert(b[1]==z);return b[0];}
B bm(B a,B b){return {ea(em(a[0],b[0]),esc(-1,em(a[1],ec(b[1])))),ea(em(a[0],b[1]),em(a[1],ec(b[0])))};}
K bn(B a){return add(en(a[0]),en(a[1]));}
B bdiv(B a,int n){for(auto&e:a)for(auto&k:e)k=divk(k,n);return a;}
B bs(int k,B a){for(auto&e:a)for(auto&c:e)c=sc(k,c);return a;}
const B Id={E{one,z},E{z,z}}, rr={E{z,one},E{z,z}}, ii={E{z,z},E{one,z}};
const K b=add(theta,mul(theta,theta)),c=sub(cf(2),b);
const B v4={E{add(sc(2,theta),c),sc(2,c)},E{b,z}}; // 4*zeta_7
const K C=add(one,sc(2,b)); // lattice L1: x+C*y=0 mod 4
const array<vector<B>,2> unit_num=[](){
 array<vector<B>,2> R;
 B u=Id;
 for(int k=0;k<3;k++){for(int t:{-1,1}){R[0].push_back(bs(t,u));R[0].push_back(bs(t,bm(u,ii)));}u=bm(u,rr);}
 B w=bs(4,Id);
 for(int k=0;k<7;k++){for(int t:{-1,1})R[1].push_back(bs(t,w));w=bdiv(bm(w,v4),4);}
 assert(w==bs(4,Id));for(int j:{0,1})for(auto k:R[j])assert(bn(k)==cf(j?16:1));
 return R;
}();
M ma(M a,M b){for(int i=0;i<4;i++)a[i]=add(a[i],b[i]);return a;}
M mm(M a,M b){return {add(mul(a[0],b[0]),mul(a[1],b[2])),add(mul(a[0],b[1]),mul(a[1],b[3])),add(mul(a[2],b[0]),mul(a[3],b[2])),add(mul(a[2],b[1]),mul(a[3],b[3]))};}
M em2(E a){return {a[0],sc(-1,a[1]),a[1],sub(a[0],a[1])};}
M bm2(B a){const M ii2={cf(6),cf(-5),cf(1),cf(-6)};return ma(em2(a[0]),mm(em2(a[1]),ii2));}
bool maps(int i,int j,B y){
 if(!i&&!j)return true;
 // y=4^j*x; require y L_j ⊆4^j L_i.
 M m=bm2(y);if(j)m=mm(m,M{cf(4),sc(-1,C),z,one});
 int d=j?4:1;for(auto&k:m){if(rk(k,d)!=z)return false;k=divk(k,d);}
 return !i||(rk(add(m[0],mul(C,m[2])),4)==z&&rk(add(m[1],mul(C,m[3])),4)==z);
}
struct Hash{size_t operator()(const K& a)const{uint64_t x=14695981039346656037ULL;for(int k:a){x^=uint64_t(int64_t(k));x*=1099511628211ULL;}return size_t(x);}};
unordered_map<K,vector<E>,Hash> elems;
void setup(int T){
 // Gram of Tr(x²) in (1,theta,theta²) is [[3,-1,5],[-1,5,-4],[5,-4,13]].
 // Inverse diagonal = (49,14,14)/49. Thus |coordinate|≤sqrt(Tr(x²)).
 int m=1;while(3*m*m<=4*T)m++;
 struct A{K x;int t;};
 vector<A> v;
 for(int i=-m;i<=m;i++)for(int j=-m;j<=m;j++)for(int k=-m;k<=m;k++){
  K a={i,j,k};int u=ip(a,a);if(3*u<=4*T)v.push_back({a,u});
 }
 for(auto [x,t]:v)for(auto [y,s]:v){
  int h=t+s-ip(x,y);if(h>T)continue;
  E e={x,y};K n=en(e);
  assert(tr(n)==h);elems[n].push_back(e);
 }
 cerr<<"E norm buckets "<<elems.size()<<endl;
}
vector<K> gens(int q){
 if(q==2) return {cf(2)};
 vector<K> best; map<int,K> g;
 for(int B=1;B<=15&&g.size()<3;B++)
  for(int a=-B;a<=B;a++)for(int b=-B;b<=B;b++)for(int c=-B;c<=B;c++){
   K h={a,b,c};if(norm(h)!=q||tr(h)<=0||sym2(h)<=0)continue;
   int r=-1;for(int s=0;s<q;s++)if(red(s*s*s+s*s-2*s-1,q)==0&&red(a+b*s+c*s*s,q)==0){assert(r<0);r=s;}
   assert(r>=0);
   if(!g.count(r)||tr(h)<tr(g[r]))g[r]=h;
 }
 assert(g.size()==3);
 for(auto [r,h]:g)best.push_back(h);
 return best;
}
vector<pair<int,B>> neighbors(K pi,int jsource){
 int i=jsource;vector<pair<int,B>> out;
 for(int j:{0,1}){
  K target=sc((1<<(2*(i+j))),pi);int raw=0,keep=0;
  for(auto& [e,vs]:elems){
   K f=sub(target,e);auto it=elems.find(f);
   if(it==elems.end())continue;
   for(const E&a:vs)for(const E&b:it->second){
    B y={a,b};if(!maps(i,j,y))continue;
    raw++;
    bool low=true;for(auto&u:unit_num[j])if((j?bdiv(bm(y,u),4):bm(y,u))<y){low=false;break;}
    if(low){assert(bn(y)==target);out.push_back({j,y});keep++;}
   }
  }
  assert(raw==keep*(int)unit_num[j].size());
  cerr<<" "<<i<<"→"<<j<<":"<<keep;
 }
 assert((int)out.size()==norm(pi)+1);
 cerr<<endl;return out;
}
int main(int argc,char**argv){
 assert(argc>1);vector<pair<int,K>> G;int T=0;
 for(int a=1;a<argc;a++){int q=atoi(argv[a]);for(auto pi:gens(q)){G.push_back({q,pi});T=max(T,16*tr(pi));}}
 assert(bn(v4)==cf(16));setup(T);
 for(auto[q,g]:G)for(int a:{0,1}){
  const auto V=neighbors(g,a);
  for(auto[j,h]:V){cout<<q<<" "<<g[0]<<" "<<g[1]<<" "<<g[2]<<" "<<a<<" "<<j;
   for(auto&e:h)for(auto&k:e)for(int t:k)cout<<" "<<t;
   cout<<"\n";
  }
 }
}
