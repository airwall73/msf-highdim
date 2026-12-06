#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <algorithm>
using namespace std;
using U=uint64_t;
const int d=10,N=10;
array<U,N+1> pos,edge_min,edge_axis;
array<int,d> coords;
array<map<U,array<U,2>>,N+1> counts;
U bins(int x) {return x? U(1)<<(4*(abs(x)-1)):0;}
void grow(int n,int k,U signature,U orbit,bool saw) {
  if(n==N)return;
  for(int j=0;j<=k && j<d;j++) for(int dir=-1;dir<=1;dir+=2) {
    if(j==k && dir==-1)continue;
    const U step=U(1)<<(5*j),next=dir==1?pos[n]+step:pos[n]-step,low=min(pos[n],next);
    if(n && next==pos[n-1])continue;
    bool ok=true,s=saw;
    for(int i=0;i<n;i++){
      if(edge_min[i]==low && edge_axis[i]==U(j)){ok=false;break;}
      if(pos[i]==next)s=false;
    }
    if(!ok)continue;
    int b=coords[j];coords[j]+=dir;
    U sign=signature+bins(coords[j])-bins(b),w=(j==k?2*(d-k):1)*orbit;
    counts[n+1][sign][0]+=w;
    if(s) counts[n+1][sign][1]+=w;
    edge_min[n]=low;edge_axis[n]=j;pos[n+1]=next;
    grow(n+1,max(k,j+1),sign,w,s);coords[j]=b;
  }
}
int main() {
  for(int j=0;j<d;j++) pos[0]+=U(15)<<(5*j);
  grow(0,0,0,1,true);
  for(int n=1;n<=N;n++)for(auto [s,c]:counts[n]) {
    int k=0; U mult=1,den=1;
    for(int j=1;j<=n;j++){int cnt=(s>>(4*(j-1)))%16;for(int i=0;i<cnt;i++){mult*=2*(d-k++);den*=i+1;}}
    mult/=den;assert(c[0]%mult==0 && c[1]%mult==0);
    cout<<n<<" "<<s<<" "<<c[0]/mult<<" "<<c[1]/mult<<"\n";
  }
}
