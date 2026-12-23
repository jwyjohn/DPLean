#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Big=boost::multiprecision::cpp_int;
using Z=int64_t;
using W=__int128;
constexpr int bits=32,L=136,D=L+5;
constexpr Z S=Z(1)<<bits;

struct I {
    Z a,b;
    I(int n=0):a(n*S),b(n*S){}
    I(Z x,Z y):a(x),b(y){assert(a<=b);}
};
Z down(W x){
    W v=x>>bits;
    assert(v>-(W(1)<<62) && v<(W(1)<<62));
    return Z(v);
}
I operator+(I x,I y){return {x.a+y.a,x.b+y.b};}
I operator-(I x){return {-x.b,-x.a};}
I operator-(I x,I y){return x+-y;}
I operator*(I x,I y){
    W a=W(x.a)*y.a,b=W(x.a)*y.b,c=W(x.b)*y.a,d=W(x.b)*y.b;
    return {down(min(min(a,b),min(c,d))),-down(-max(max(a,b),max(c,d)))};
}
I operator/(I x,I y){
    assert(y.a>0);
    return x*I(Z(W(S)*S/y.b),Z((W(S)*S+y.a-1)/y.a));
}
I rat(int a,int b){return {S*a/b,(S*a+b-1)/b};}
I pos(I x){return {max(Z(0),x.a),max(Z(0),x.b)};}
I sq(I x){return pos(x*x);}
I root(I x){
    assert(x.b>=0);
    auto f=[](Z u){
        W t=W(u)*S;
        Z v=Z(__builtin_sqrt(double(t)));
        while(W(v)*v>t)--v;
        while(W(v+1)*(v+1)<=t)++v;
        assert(v>=0 && W(v)*v<=t && W(v+1)*(v+1)>t);
        return v;
    };
    return {f(max(Z(0),x.a)),f(x.b)+1};
}
I span(I x,I y){return {x.a,y.b};}
I upper(I x){return {x.b,x.b};}
I lower(I x){return {x.a,x.a};}
double realval(Z x){return double(x)/S;}
using Vec=array<I,D>;
using Small=array<I,5>;
constexpr int N=192,K=72;
Big choose[L+3][L+3];
I ratio_sqrt(const Big& a,const Big& d){
    Big w=(a*a<<(bits*2))/d;
    assert(w<Big(10000*S)*(10000*S));
    Z u=sqrt(w).convert_to<Z>();
    assert(Big(u)*u<=w && Big(u+1)*(u+1)>w);
    return a<0?I(-u-1,-u):I(u,u+1);
}

// z=k/(n-k)，在区间上计算归一化系数。
Vec fixed_k(int k,int A,int B,int m,int last){
    Vec v{};
    v[2]=-1;
    Big prev=0,g=-1,den=1;
    if(A==B){
        for(int j=2;j<last;++j){
            Big t=-j*(m-A)*g-j*Big(k*m+(k-j+1)*A)*m*prev;
            den*=Big(j+1)*m*(k*m+(k-j)*A);
            prev=g;
            g=t;
            v[j+1]=ratio_sqrt(g,den);
        }
        return v;
    }
    array<Big,D> a{},b{},c{};
    b[0]=-1;
    Big hi=1,lo=1;
    for(int j=2;j<last;++j){
        int l=k*m+(k-j)*A,h=k*m+(k-j)*B;
        assert(min(l,h)>0);
        hi*=Big(j+1)*m*max(l,h);
        lo*=Big(j+1)*m*min(l,h);
        int p=k*m+(k-j+1)*A,t=k*m+(k-j+1)*B;
        int u=0,w=0;
        for(int i=0;i<=j-1;i++){
            c[i]=(m-A)*b[i]+Big(m)*p*a[i];
            if(i)c[i]+=(m-B)*b[i-1]+Big(m)*(p+t)*a[i-1];
            if(i>=2)c[i]+=Big(m)*t*a[i-2];
            c[i]*=-j;
            if(c[i]*choose[j-1][u]<c[u]*choose[j-1][i])u=i;
            if(c[i]*choose[j-1][w]>c[w]*choose[j-1][i])w=i;
        }
        auto denom=[&](int i,bool low)->Big{
            return ((c[i]<0)==low?lo:hi)*choose[j-1][i]*choose[j-1][i];
        };
        Big left=denom(u,true),right=denom(w,false);
        if(c[u]*c[u]>400*left || c[w]*c[w]>400*right){
            v[j+1]=I(-21*S,21*S);
            return v;
        }
        v[j+1]=span(ratio_sqrt(c[u],left),ratio_sqrt(c[w],right));
        swap(a,b);swap(b,c);
    }
    return v;
}

struct Data{
    I q,t,d,b,x,c,B,Q,sigma;
    Vec v;
    int last;
    Data(I q,I t,int n=0):q(q),t(t),last(n?min(n,L+2):L+2){
        d=1-q;b=1-2*q;
        x=q*t/(1-q*t);
        c=d*t/(2*(1-q*t));
        Q=q/d;
        B=b*root(t/(d*(1-q*t)));
        sigma=1-t/2;
        v={};
    }
};

// 大 k 的三项递推，用反向消元控制区间宽度。
bool large_k(Data& d){
    auto& v=d.v;
    v[2]=-1;
    Vec u{},w{},f{};
    for(int j=2;j<=L+1;++j){
        I z=root((j+1)*(1-(j-1)*d.x));
        I h=-j*d.B/z,i=-root(j*(1-(j-2)*d.x))/z;
        u[j]=h;w[j]=i;
        I val=0;
        f[j+1]=1;f[j+2]=0;
        for(int l=j;l>=2;--l){
            I t=f[l+1]*u[l]+f[l+2]*w[l+1];
            Z r=l==2?0:(t.a+t.b)/2;
            f[l]={r,r};
            val=val+(t-f[l])*v[l];
        }
        if(val.b>20*S || val.a< -20*S)return false;
        v[j+1]=val;
    }
    return true;
}

// 计算各个 r 次数的系数。E 和 H 分别为标准化后的三阶与四阶矩参数。
struct Moments{Vec M{},Z2{};Small N2{};};
array<Moments,5> moments(const Data& d,int high){
    auto& v=d.v;
    I x=d.x;
    I e0[3]{0,d.B/2,d.B},e1[3]{d.B,d.B/2,0};
    I b2=sq(d.B);
    Small E2[3]{{0,0,b2},{0,b2,0},{b2,0,0}},T[3];
    for(int s=0;s<3;++s)
        T[s]={high*(x+d.B*e0[s])-E2[s][0],high*d.B*e1[s]-x-E2[s][1],-E2[s][2]};
    array<Moments,5> res{};
    const int weights[3]={1,2,1},total[5]={1,4,6,4,1};
    Vec z{};
    for(int j=1;j<=d.last;++j)z[j]=root(j*(1-(j-2)*x));
    for(int j=0;j<=min(d.last,L);++j){
        I a=v[j],m=pos(1-(j-1)*x);
        I t=j?z[j]*v[j-1]:I(0),u=z[j+1]*v[j+1];
        I p=j>=2?z[j]*z[j-1]*v[j-2]:I(0);
        I h=z[j+1]*z[j+2]*v[j+2];
        I y=I(j*(j-1)/2)*a;
        I r1=j*root(j+1)*v[j+1];
        I g=j*root(m)*a;
        I f=root((j+1)*(j+2)*pos(m-x))*v[j+2];
        I l=I((j+1)*(j+2)/2)*sq(v[j+2]);
        Small C[3],V[3];
        for(int s=0;s<3;s++){
            C[s]={-p/2-(j-1)*t*e0[s]-y*E2[s][0],
                  -(j-1)*t*e1[s]-y*E2[s][1]-j*m*a-j*e0[s]*u,
                  -y*E2[s][2]-j*e1[s]*u-h/2};
            I g0=g+r1*e0[s==2?2:0],g1=g+r1*e0[s==0?0:2];
            I f0=f+r1*e1[s==2?2:0],f1=f+r1*e1[s==0?0:2];
            V[s]={g0*g1,g0*f1+g1*f0+l*T[s][0],f0*f1+l*T[s][1],l*T[s][2]};
        }
        for(int s=0;s<3;++s)for(int k=0;k<3;++k){
            auto& o=res[s+k];
            int mult=weights[s]*weights[k];
            for(int i=0;i<=2;i++){
                if(j>=2)o.M[j-2+i]=o.M[j-2+i]+mult*a*C[s][i];
                if(j==2)o.N2[i]=o.N2[i]+mult*a*C[s][i];
                for(int h2=0;h2<=2;h2++){
                    int index=j-2+i+h2;
                    if(index>=0)o.Z2[index]=o.Z2[index]+mult*C[s][i]*C[k][h2];
                }
                for(int h2=0;h2<=3;h2++){
                    int index=j-1+i+h2;
                    if(index>=0)o.Z2[index]=o.Z2[index]+mult*T[s][i]*V[k][h2];
                }
            }
        }
    }
    for(int s=0;s<=4;++s)for(int j=1;j<D;++j){
        auto& o=res[s];
        o.M[j]=o.M[j]/total[s];
        o.Z2[j]=o.Z2[j]/total[s];
        if(j<=2)o.N2[j]=o.N2[j]/total[s];
    }
    return res;
}

bool verbose=false;
Z least=10*S;
int checked=0;
I log_upper(I x){
    I t=upper((x-1)/(x+1));
    if(t.b>S/2)return 10;
    I r=t,sum=0;
    for(int j=1;j<=31;j+=2){
        sum=sum+r/j;
        r=r*sq(t);
    }
    return 2*(sum+r);
}
bool counts(const Data& d){
    I y=0;
    for(int j=d.last;j>=2;--j)y=upper(sq(d.v[j]))+y*rat(3,4);
    I K0=1+(1+d.x)/2*rat(9,16)*y+rat(1,100000000);
    if(K0.b>3*S)return false;
    I l=d.sigma*log_upper(upper(K0));
    I W0=(1+d.x)*d.sigma*(1+d.c)/4;
    I f0=rat(693,500)+d.b*rat(63,160);
    I U=sq(d.c/d.d)/24;
    // 二次项以下的系数用 Horner 下界合并。
    I h=1+U*sq(f0),i=2*U*f0;
    I s=rat(6,7),t=rat(4,49);
    I a=W0*sq(f0)-l*h;
    I b=2*W0*f0-l*i-s*h;
    I c=W0-l*U-s*i-t*h;
    I g=c-(s*U+t*i+t*U*rat(807,500))*rat(807,500);
    if(g.a<=0 || a.a<=0 || (b.a<0 && (4*a*g-sq(lower(b))).a<=0)){
        if(verbose)cerr<<"count "<<realval(K0.b)<<" "<<realval(a.a)<<" "<<realval(b.a)<<" "<<realval(g.a)<<endl;
        return false;
    }
    return true;
}

Vec baseG;
bool verify(Data& d){
    if(!counts(d))return false;
    I c=d.c;
    for(int i=0;i<=1;++i){
        I e=i*(1-d.Q),h=d.Q+(1-d.Q)*e;
        I v=i==0?d.d-4*c*h/(1+c):e+(2-c)*d.d*h/3-2*sq(e)/3-4*c*(2-c)*sq(h)/(3*(1+c));
        if(v.a<0){
            if(verbose)cerr<<"constant "<<i<<" "<<realval(v.a)<<endl;
            return false;
        }
    }
    Vec G=baseG;
    I boost=d.b*rat(7,10);
    for(int j=0;j<=22;++j){
        I y=2*boost/(j+1)+(j==1?sq(boost):I(0));
        G[j+1]=G[j+1]+y;
        G[j+3]=G[j+3]-y/30;
    }
    d.v[0]=root(2/(1+d.x));
    for(int high=0;high<=1;++high){
        auto m=moments(d,high);
        for(int s=0;s<=4;++s){
            Moments& o=m[s];
            I ge=c*(1-c)*(1-d.Q)*rat(4-s,4)*(1+high*d.b*(2-c)/3);
            for(int a=0;a<3;++a){
                I u=a==2?rat(1,2):c,v=a==0?c:rat(1,2);
                I p=1+(u+v)/2,bb=2-u-v;
                I nn=(1-u*v)/3,zz=(2-3*(u+v)/2+u*v)/3;
                Z cur=0;
                array<Z,D> vals{};
                for(int j=D-1;j>=1;--j){
                    I val=p*((1-c)*G[j]+(j==1?ge:I(0)))+bb*o.M[j]-zz*o.Z2[j];
                    if(j<=2)val=val-nn*o.N2[j];
                    if(j+2<D)val=val-2*sq(d.v[j+2]);
                    vals[j]=val.a;
                    cur=val.a+min(Z(0),Z((3*W(cur))>>2));
                }
                if(cur<=S*3/100){
                    cur=100*S;
                    for(int l=0;l<48;++l){
                        Z y=0;
                        for(int j=D-1;j>=1;--j)y=vals[j]+Z(W(y)*(l+(y<0))>>6);
                        cur=min(cur,y);
                    }
                }
                if(cur<=S*3/100){
                    if(verbose)cerr<<"moments "<<high<<","<<s<<","<<a<<" "<<realval(cur)<<endl;
                    return false;
                }
                least=min(least,cur);
            }
        }
    }
    ++checked;
    return true;
}

void small(int k,int i=0,int parts=1){
    int m=parts*(N-k),A=k*i,B=k*(i+1);
    Data d(span(rat(A,A+m),rat(B,B+m)),rat(1,k));
    d.v=fixed_k(k,A,B,m,L+2);
    bool ok=true;
    for(auto y:d.v)if(y.a< -20*S || y.b>20*S)ok=false;
    if(ok && verify(d))return;
    if(parts>=4096){cerr<<"small "<<k<<" "<<i<<"/"<<parts<<endl;abort();}
    small(k,2*i,2*parts);
    small(k,2*i+1,2*parts);
}
void large(int i=0,int u=1,int j=0,int v=1){
    I q=span(rat(i,2*u),rat(i+1,2*u));
    I t=sq(span(rat(j,v),rat(j+1,v)))/K;
    Data d(q,t);
    if(large_k(d) && verify(d))return;
    if(u*v>=(1<<25)){cerr<<"large "<<i<<"/"<<u<<" "<<j<<"/"<<v<<endl;abort();}
    if(u<=v){
        large(2*i,2*u,j,v);large(2*i+1,2*u,j,v);
    }else{
        large(i,u,2*j,2*v);large(i,u,2*j+1,2*v);
    }
}
int main(int argc,char** argv){
    for(int j=0;j<=L+2;++j){
        choose[j][0]=1;
        for(int i=1;i<=j;++i)choose[j][i]=choose[j-1][i-1]+choose[j-1][i];
    }
    for(int i=0;i<=22;++i)for(int j=0;j<=22;++j){
        I y=rat(1,(i+1)*(j+1));
        baseG[i+j]=baseG[i+j]+y;
        baseG[i+j+2]=baseG[i+j+2]-y/30;
    }
    string mode=argc>1?argv[1]:"all";
    assert(mode=="finite"||mode=="large"||mode=="small"||mode=="all");
    if(mode=="all"||mode=="finite"){
        verbose=true;
        for(int n=5;n<N;n++)for(int k=2;2*k<n;++k){
            Data d(rat(k,n),rat(1,k),n);
            d.v=fixed_k(k,k,k,n-k,d.last);
            if(!verify(d)){cerr<<n<<" "<<k<<endl;return 1;}
        }
        verbose=false;
        cout<<"finite "<<checked<<" "<<least<<endl;
    }
    if(mode=="all"||mode=="small"){
        int residue=argc==3?stoi(argv[2]):-1;
        assert(argc==1||argc==2||(argc==3&&mode=="small"&&residue>=0&&residue<4));
        for(int k=2;k<K;++k){
            if(residue!=-1 && k%4!=residue)continue;
            small(k);
        }
        cout<<"small "<<residue<<" "<<checked<<" "<<least<<endl;
    }
    if(mode=="all"||mode=="large"){
        large();
        cout<<"large "<<checked<<" "<<least<<endl;
    }
}
