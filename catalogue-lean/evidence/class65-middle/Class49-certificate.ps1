#Requires -Version 7.4
<#
Replay the additional Class 49 certificates in Class 65 of NO_FLAT_BAND_CLASSES.md.
Energy endpoints in the embedded table are in hundredths of E/(4*pi^2).
The earlier interval E/(4*pi^2) <= 12.38 is documented in Classes 49-63.
This script needs PowerShell 7.4 or later and no external numerical libraries.
Run: pwsh -File ./Class49-certificate.ps1
#>
param([ValidateRange(1,64)][int]$Workers=[Math]::Min(12,[Environment]::ProcessorCount))
$ErrorActionPreference='Stop'
$source=@'

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Globalization;
public static class A49Annulus {
  struct G {
    public long X,Y;
    public G(long x,long y){X=x;Y=y;}
    public static G operator +(G a,G b)=>new G(a.X+b.X,a.Y+b.Y);
    public static G operator -(G a)=>new G(-a.X,-a.Y);
    public static G operator *(G a,G b)=>new G(a.X*b.X-a.Y*b.Y,a.X*b.Y+a.Y*b.X);
    public static G operator *(G a,long c)=>new G(a.X*c,a.Y*c);
    public G Conj()=>new G(X,-Y);
    public bool Nz=>X!=0||Y!=0;
  }
  const long D=6689280000L; // Hadamard transformed potential
  static readonly Dictionary<(int,int),G>[,] V=Potential();
  static Dictionary<(int,int),G>[,] Mat(int n,int m){
    var v=new Dictionary<(int,int),G>[n,m];
    for(int i=0;i<n;i++)for(int j=0;j<m;j++)v[i,j]=new Dictionary<(int,int),G>();
    return v;
  }
  static void Add(Dictionary<(int,int),G> v,(int,int) q,G z){v.TryGetValue(q,out G a);v[q]=a+z;}
  static Dictionary<(int,int),G>[] Alpha(){
    var a=new Dictionary<(int,int),G>[5];
    for(int i=0;i<5;i++)a[i]=new Dictionary<(int,int),G>();
    a[2][(0,0)]=new G(330,0);a[2][(1,0)]=a[2][(-1,0)]=new G(-60,0);
    a[2][(1,1)]=a[2][(-1,-1)]=new G(-5,0);
    a[3][(1,0)]=new G(30,0);a[3][(0,0)]=a[3][(2,0)]=new G(-15,0);
    a[3][(1,1)]=new G(0,-20);a[3][(0,1)]=a[3][(2,1)]=new G(0,10);
    a[4][(0,1)]=new G(98,0);
    for(int i=3;i<=4;i++)foreach(var x in a[i])a[4-i][(-x.Key.Item1,-x.Key.Item2)]=x.Value.Conj();
    return a;
  }
  static Dictionary<(int,int),G>[,] Ax(int[] rows,int[] cols){
    var v=Mat(rows.Length,cols.Length);var a=Alpha();
    for(int i=0;i<rows.Length;i++)for(int j=0;j<cols.Length;j++){
      int p=rows[i],q=cols[j],s=p-q;
      if(Math.Abs(s)>2)continue;
      foreach(var x in a[s+2])v[i,j][x.Key]=x.Value*new G(2*p+1,1)*new G(2*q+1,1);
    }
    return v;
  }
  static Dictionary<(int,int),G> Star(Dictionary<(int,int),G> c){
    var d=new Dictionary<(int,int),G>();foreach(var x in c)d[(-x.Key.Item1,-x.Key.Item2)]=x.Value.Conj();return d;
  }
  static void Conv(Dictionary<(int,int),G> c,Dictionary<(int,int),G> a,Dictionary<(int,int),G> b,G f){
    foreach(var x in a)foreach(var y in b)Add(c,(x.Key.Item1+y.Key.Item1,x.Key.Item2+y.Key.Item2),x.Value*y.Value*f);
  }
  static Dictionary<(int,int),G>[,] Potential(){
    var P=new[]{-2,-1,0,1};var J=new[]{-4,-3,2,3};var g=new[]{1340,1950,1950,1340};
    var a=Ax(P,P);var l=Ax(P,J);var r=Ax(J,P);var z=Mat(8,8);
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
      foreach(var x in a[i,j])Add(z[i+4,j],x.Key,x.Value*(-D/1600L));
      for(int k=0;k<4;k++){
        Conv(z[i,j],Star(r[k,i]),r[k,j],new G(-g[k],0));
        Conv(z[i+4,j+4],l[i,k],Star(l[j,k]),new G(-g[k],0));
        Conv(z[i+4,j],l[i,k],r[k,j],new G(0,k<2?g[k]:-g[k]));
      }
      z[j,i+4]=Star(z[i+4,j]);
    }
    var v=Mat(8,8);
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)
      for(int k=0;k<2;k++)for(int l2=0;l2<2;l2++){
        int s=(i>=4&&k==1?-1:1)*(j>=4&&l2==1?-1:1);
        foreach(var x in z[(i%4)+4*k,(j%4)+4*l2])Add(v[i,j],x.Key,x.Value*s);
      }
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
      var ks=v[i,j].Where(x=>!x.Value.Nz).Select(x=>x.Key).ToArray();
      foreach(var k in ks)v[i,j].Remove(k);
    }
    return v;
  }
  static int Sign(int i)=>i<4?-1:1;
  struct I {
    public double A,B;
    public I(double a,double b){A=a;B=b;}
    public static double lo(double a)=>Math.BitDecrement(a); public static double hi(double a)=>Math.BitIncrement(a);
    public static I div(long a,long b){if(a==0)return new I();if(a<0)return -div(-a,b);if(a>9007199254740992L||b<=0)throw new Exception("Division domain");if(b>9007199254740992L)return new I(lo((double)a/hi((double)b)),hi((double)a/lo((double)b)));double z=(double)a/b;return new I(lo(z),hi(z));}
    public bool Zero=>A==0&&B==0;
    public static I operator -(I x)=>new I(-x.B,-x.A);
    public static I operator +(I a,I b)=>a.Zero?b:b.Zero?a:new I(lo(a.A+b.A),hi(a.B+b.B));
    public static I operator -(I a,I b)=>a+-b;
    public static I operator *(I a,I b){
      if(a.Zero||b.Zero)return new I();
      double p=a.A*b.A,q=a.A*b.B,r=a.B*b.A,s=a.B*b.B;
      return new I(lo(Math.Min(Math.Min(p,q),Math.Min(r,s))),hi(Math.Max(Math.Max(p,q),Math.Max(r,s))));
    }
    public I Inv()=>new I(lo(1/B),hi(1/A));
    public int Sgn()=>A>0?1:B<0?-1:0;
    public double MinAbs()=>A>0?A:B<0?-B:0;
    public double Mid()=>.5*(A+B);
  }
  struct Vd {
    public I X,Y;
    public Vd(I x,I y){X=x;Y=y;}
    public bool Nz=>!X.Zero||!Y.Zero;
    public Vd Conj()=>new Vd(X,-Y);
    public static Vd operator +(Vd a,Vd b)=>new Vd(a.X+b.X,a.Y+b.Y);
    public static Vd operator -(Vd a,Vd b)=>new Vd(a.X-b.X,a.Y-b.Y);
    public static Vd operator *(Vd a,I b)=>new Vd(a.X*b,a.Y*b);
    public static Vd operator *(Vd a,Vd b)=>new Vd(a.X*b.X-a.Y*b.Y,a.X*b.Y+a.Y*b.X);
    public Complex Mid()=>new Complex(X.Mid(),Y.Mid());
  }
  static int K(int i,int j)=>i*(i+1)/2+j;
  static Vd Load(Vd[] A,int i,int j)=>i>=j?A[K(i,j)]:A[K(j,i)].Conj();
  class Setup {
    public Vd[] A;public int N,Count;public double Wmin;public int[][] Adj;public bool IsLower;
  }
  static int[][] Graph(Vd[] a,int N){
    var graph=new HashSet<int>[N];for(int i=0;i<N;i++)graph[i]=new HashSet<int>();
    for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(a[K(i,j)].Nz){graph[i].Add(j);graph[j].Add(i);}
    int[][] result=new int[N][];
    var act=new bool[N];Array.Fill(act,true);
    for(int k=0;k<N;k++){
      int r=-1,deg=int.MaxValue;for(int i=0;i<N;i++)if(act[i]&&graph[i].Count<deg){r=i;deg=graph[i].Count;}
      var ns=graph[r].ToArray();Array.Sort(ns);act[r]=false;
      result[k]=new int[ns.Length+1];result[k][0]=r;Array.Copy(ns,0,result[k],1,ns.Length);
      for(int i=0;i<ns.Length;i++){
        int x=ns[i];graph[x].Remove(r);
        for(int j=0;j<i;j++){var y=ns[j];graph[x].Add(y);graph[y].Add(x);}
      }
      graph[r].Clear();
    }
    return result;
  }
  static (int,double) Ieee(Setup s){
    int pos=0;double min=double.PositiveInfinity;var a=s.A;
    foreach(var list in s.Adj){
      int r=list[0];var p=a[K(r,r)].X;int sign=p.Sgn();if(sign==0)return(-1,0);
      if(sign>0)pos++;
      min=Math.Min(min,p.MinAbs());var q=p.Inv();
      var row=new Vd[list.Length];for(int i=1;i<list.Length;i++)row[i]=Load(a,list[i],r);
      for(int i=1;i<list.Length;i++){
        var x=row[i]*q;
        for(int j=1;j<=i;j++){
          int ik=K(list[i],list[j]);var z=x*row[j].Conj();a[ik]=a[ik]-z;
          if(i==j)a[ik].Y=new I();
        }
      }
    }
    return (pos,min);
  }
  class DSU {
    int[] P;public DSU(int n){P=Enumerable.Range(0,n).ToArray();}
    public int F(int i){while(P[i]!=i){P[i]=P[P[i]];i=P[i];}return i;}
    public void Merge(int i,int j){i=F(i);j=F(j);if(i!=j)P[Math.Max(i,j)]=Math.Min(i,j);}
  }
  static long SqrtFloor(long x){
    if(x<0)return -1;long z=(long)Math.Sqrt(x);
    while((z+1)*(z+1)<=x)z++;while(z*z>x)z--;return z;
  }
  static long CeilDiv(long a,long b)=>a>=0?(a+b-1)/b:a/b;
  static long FloorDiv(long a,long b)=>a>=0?a/b:(a-b+1)/b;
  static List<Setup> FastBuild(int l,int u,int b1,int b2,int margin){
    const long sd=12800L, dd=D*sd;
    if(margin<0||margin>23)throw new ArgumentException("margin");
    int mid=l+u, span=u-l;long em=64L*mid, er=64L*span;
    Func<(int,int),long> h=m=>(8L*m.Item1+b1)*(8L*m.Item1+b1)+(8L*m.Item2+b2)*(8L*m.Item2+b2);
    long ulo=(em-er-37*sd+199)/200,uhi=(em+er+37*sd)/200;
    if(em-er-37*sd<=0)ulo=0;
    var list=new List<(int,int)>();var core=new HashSet<(int,int)>();
    long xm=SqrtFloor(uhi);
    for(long x=CeilDiv(-xm-b1,8);x<=FloorDiv(xm-b1,8);x++){
      long hh=(8*x+b1)*(8*x+b1), ym=SqrtFloor(uhi-hh);
      if(ym<0)continue;long yi=ulo>hh?SqrtFloor(ulo-hh-1)+1:0;
      for(int sg=0;sg<2;sg++){
        long aa=sg==0?yi:-ym,bb=sg==0?ym:-Math.Max(yi,1);
        for(long y=CeilDiv(aa-b2,8);y<=FloorDiv(bb-b2,8);y++){
          var q=((int)x,(int)y);long z=Math.Abs(h(q)*200-em)-er;bool inc=z<=0;
          if(!inc){var rho=AllRho(q,h,em,null);for(int i=0;!inc&&i<8;i++)if((z-margin*sd)*D<=rho[i]*sd)inc=true;}
          if(inc){core.Add(q);list.Add(q);}
        }
      }
    }
    list=list.OrderByDescending(x=>Math.Abs(h(x)*200-em)).ThenBy(x=>x.Item1).ThenBy(x=>x.Item2).ToList();
    var ids=new Dictionary<(int,int),int>();for(int i=0;i<list.Count;i++)ids[list[i]]=i;
    var uf=new DSU(list.Count);var border=new Dictionary<(int,int,int),List<(int,G)>>();
    var ins=new List<(int,int,G)>();
    for(int a=0;a<list.Count;a++){
      var m=list[a];int ia=8*a;
      foreach(var t in vEntries){
        int i=t.I,j=t.J;var q=(m.Item1-t.X,m.Item2-t.Y);
        if(ids.TryGetValue(q,out int p)){
          uf.Merge(a,p);
          if(ia+i>=8*p+j)ins.Add((ia+i,8*p+j,t.C));
        }else{
          var k=(q.Item1,q.Item2,j);
          if(!border.TryGetValue(k,out var o)){o=new List<(int,G)>();border[k]=o;}
          else uf.Merge(a,o[0].Item1/8);
          o.Add((ia+i,t.C));
        }
      }
    }
    var comp=new Dictionary<int,List<int>>();
    for(int a=0;a<list.Count;a++){
      int k=uf.F(a);
      if(!comp.TryGetValue(k,out var ns)){ns=new List<int>();comp[k]=ns;}
      ns.Add(a);
    }
    var pieces=new List<Setup>();var own=new Setup[list.Count];var number=new int[list.Count];
    foreach(var group in comp.Values){
      int n=8*group.Count;
      var q=new Setup{A=new Vd[n*(n+1)/2],N=n,Count=group.Count,Wmin=double.PositiveInfinity,IsLower=true};
      pieces.Add(q);
      for(int i=0;i<group.Count;i++){
        int j=group[i];own[j]=q;number[j]=8*i;long hr=h(list[j])*200-em;
        for(int a=0;a<8;a++){
          int k=8*i+a; q.A[K(k,k)]=new Vd(I.div(Sign(a)*hr-er,sd),new I());
        }
      }
    }
    foreach(var (i,j,c) in ins){
      var q=own[i/8];int n=number[i/8]+i%8,k=number[j/8]+j%8;
      q.A[K(n,k)]=q.A[K(n,k)]+new Vd(I.div(c.X,D),I.div(c.Y,D));
    }
    var rhoCache=new Dictionary<(int,int),long[]>();
    foreach(var col in border){
      var (a,b,j)=col.Key;var m=(a,b);
      if(!rhoCache.TryGetValue(m,out var rho)){rho=AllRho(m,h,em,core);rhoCache[m]=rho;}
      long w=(Math.Abs(h(m)*200-em)-er)*D-rho[j]*sd;
      if(w<=0)throw new Exception("Exterior sign guard failed");
      var z=col.Value;var q=own[z[0].Item1/8];var inv=-I.div(dd,w);
      q.Wmin=Math.Min(q.Wmin,w/(double)dd);
      var nn=new int[z.Count];var vv=new Vd[z.Count];
      for(int i=0;i<z.Count;i++){
        nn[i]=number[z[i].Item1/8]+z[i].Item1%8;
        vv[i]=new Vd(I.div(z[i].Item2.X,D),I.div(z[i].Item2.Y,D));
      }
      for(int i=0;i<z.Count;i++)for(int k=0;k<z.Count;k++)if(nn[i]>=nn[k]){
        var t=(vv[i]*vv[k].Conj())*inv;if(nn[i]==nn[k])t.Y=new I();
        q.A[K(nn[i],nn[k])]=q.A[K(nn[i],nn[k])]+t;
      }
    }
    foreach(var q in pieces){
      for(int i=0;i<q.N;i++)q.A[K(i,i)].Y=new I();
      q.Adj=Graph(q.A,q.N);
    }
    return pieces;
  }
  public static string FastTest(int l,int u,int b1,int b2,int margin){
    var pieces=FastBuild(l,u,b1,b2,margin);
    double min=double.PositiveInfinity,w=double.PositiveInfinity;
    int n=0,largest=0;
    foreach(var a in pieces){
      n+=a.N;largest=Math.Max(largest,a.N);w=Math.Min(w,a.Wmin);
      var aresult=Ieee(a);if(aresult.Item1!=a.N/2)return "";
      min=Math.Min(min,aresult.Item2);
    }
    return n+" "+largest+" "+min.ToString("R",CultureInfo.InvariantCulture)+" "+w.ToString("R",CultureInfo.InvariantCulture);
  }
  struct RhoTerm {
    public int X,Y;public long[] Same,Diff;
    public RhoTerm(int x,int y){X=x;Y=y;Same=new long[8];Diff=new long[8];}
  }
  static readonly long[] rhoDiag=Enumerable.Range(0,8).Select(i=>V[i,i][(0,0)].X*Sign(i)).ToArray();
  static readonly RhoTerm[] rhoTerms=MakeRho();
  static readonly (int I,int J,int X,int Y,G C)[] vEntries=MakeEntries();
  static RhoTerm[] MakeRho(){
    var all=new Dictionary<(int,int),RhoTerm>();
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)foreach(var t in V[i,j]){
      if(i==j&&t.Key==(0,0))continue;
      if(!all.TryGetValue(t.Key,out var v)){v=new RhoTerm(t.Key.Item1,t.Key.Item2);all[t.Key]=v;}
      long c=Math.Abs(t.Value.X)+Math.Abs(t.Value.Y);
      if(Sign(i)==Sign(j))v.Same[i]+=c;else v.Diff[i]+=c;
    }
    return all.Values.ToArray();
  }
  static (int,int,int,int,G)[] MakeEntries(){
    var v=new List<(int,int,int,int,G)>();
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)foreach(var x in V[i,j])v.Add((i,j,x.Key.Item1,x.Key.Item2,x.Value));
    for(int i=0;i<8;i++){long z=0;foreach(var w in v)if(w.Item1==i)z+=Math.Abs(w.Item5.X)+Math.Abs(w.Item5.Y);if(z>=14*D)throw new Exception("Coarse tail guard");}
    return v.ToArray();
  }
  static long[] AllRho((int,int) m,Func<(int,int),long> h,long e,HashSet<(int,int)> core){
    int si=h(m)*200<e?-1:1;
    var R=new long[8];for(int i=0;i<8;i++)R[i]=-si*rhoDiag[i];
    foreach(var q in rhoTerms){
      var z=(m.Item1-q.X,m.Item2-q.Y);
      if(core!=null&&core.Contains(z))continue;
      int s=h(z)*200<e?-1:1;
      var T=s==si?q.Same:q.Diff;
      for(int i=0;i<8;i++)R[i]+=T[i];
    }
    return R;
  }
  public static bool Analytic(int l,int u){
    const long S=1000000L;
    if(l>=2196400)return true;
    if(l<550000)return false;
    long a=SqrtFloor((l+1500L)*10000000000L)+SqrtFloor((l-13300L)*10000000000L);
    long b=SqrtFloor((u+1500L)*10000000000L)+SqrtFloor((u-13300L)*10000000000L)+2;
    long m=((a+S/2)/S)*S;
    return a>=m-S/2&&b<=m+S/2&&a*(S-Math.Max(m-a,b-m))>148*S*S;
  }

  static BigInteger BCeil(BigInteger a,BigInteger b)=>(a+b-1)/b;
  static BigInteger BSqrt(BigInteger a){
    if(a<2)return a;
    var x=BigInteger.One<<((int)(a.GetBitLength()+1)/2);
    while(true){var z=(x+a/x)/2;if(z>=x)return x;x=z;}
  }
  static BigInteger RootCeil(BigInteger a,BigInteger d){
    var k=BSqrt(a/(d*d));return k*k*d*d==a?k:k+1;
  }
  static long PurePivot(int start,int finish){
    const long S=100000000L;
    long x=(119L*(2*start+1)-52)*S/200;
    for(int n=start-2;n>=finish;n-=2){
      long f=49L*(2*n+3);
      x=(2*n+1)*S-(long)BCeil((BigInteger)f*f*S*S,10000L*x);
    }
    return x;
  }
  public static string VerifyVertical(int theta,int K0,int dp,int dn,int span,int clamp,int ratioBound,int coarseBound,int[] g){
    bool strong=theta==6&&K0==10&&dp==8&&dn==4;
    bool baseCase=theta==7&&K0==11&&dp==15&&dn==12;
    if(!strong&&!baseCase)throw new ArgumentException("Vertical parameters");
    if(strong&&(PurePivot(63,3)<396400000L||PurePivot(64,4)<518700000L))throw new Exception("Pure tail");
    const long S=100000000L;int N=10*(2*span+1);
    long[] bs={100000000,81600000,55700000,89800000,58600000};
    int Ni(int i)=>i%10-5;
    int Ri(int i)=>i/10-span;
    int Id(int n,int r)=>n+5+10*(r+span);
    int Pair(int n)=>n>=0?n:-1-n;
    bool Inside(int n,int r)=>n>=-5&&n<=4&&Math.Abs(r)<=span;
    var alpha=Alpha();
    var a=new List<(int J,int Q,G C)>[N];
    var b=new List<(int J,BigInteger W)>[N];
    for(int i=0;i<N;i++){
      int n=Ni(i),r=Ri(i);
      a[i]=new List<(int,int,G)>();b[i]=new List<(int,BigInteger)>();
      for(int m=n-2;m<=n+2;m++){
        var l=new Dictionary<int,long>();
        foreach(var item in alpha[n-m+2]){
          int q=item.Key.Item1,s=item.Key.Item2;
          if(!Inside(m,r-s))continue;
          a[i].Add((Id(m,r-s),q,item.Value*new G(10*n+5,theta)*new G(10*m+5,theta)));
          l.TryGetValue(s,out long p);l[s]=p+5*(Math.Abs(item.Value.X)+Math.Abs(item.Value.Y));
        }
        long u=(10*n+5)*(10*n+5)+theta*theta,v=(10*m+5)*(10*m+5)+theta*theta;
        foreach(var item in l)b[i].Add((Id(m,r-item.Key),RootCeil((BigInteger)100*item.Value*item.Value*u*v,1)));
      }
    }
    var R=new Dictionary<int,BigInteger>[N];var Rcoarse=new Dictionary<int,BigInteger>[N];
    var Y=new Dictionary<(int J,int q),(BigInteger a,BigInteger b,BigInteger d)>[N];
    for(int i=0;i<N;i++){R[i]=new();Rcoarse[i]=new();Y[i]=new();}
    void AddR(Dictionary<int,BigInteger>[] m,int i,int j,BigInteger x){m[i].TryGetValue(j,out var w);m[i][j]=w+x;}
    void Sym(Dictionary<int,BigInteger>[] m,int i,int j,BigInteger x){AddR(m,i,j,x);AddR(m,j,i,x);}
    void AddY(int i,int j,int q,BigInteger a0,BigInteger b0,BigInteger d){
      if(a0.IsZero&&b0.IsZero)return;
      if(d<0){d=-d;a0=-a0;b0=-b0;}
      if(Y[i].TryGetValue((j,q),out var v)){
        var e=BigInteger.GreatestCommonDivisor(d,v.d);
        Y[i][(j,q)]=(a0*(v.d/e)+v.a*(d/e),b0*(v.d/e)+v.b*(d/e),d*(v.d/e));
      }else Y[i][(j,q)]=(a0,b0,d);
    }
    void YProd(int i,int j,long amp0,long dd){
      long d=200000000L*dd;
      foreach(var z in a[i])AddY(z.J,j,-z.Q,z.C.Y*amp0,z.C.X*amp0,d);
      foreach(var z in a[j])AddY(i,z.J,z.Q,z.C.Y*amp0,-z.C.X*amp0,d);
    }
    long Dist(int r)=>Math.Min(dp+r*r,K0*K0+dn-r*r);
    long amp=theta==7?8680:9065;
    for(int n=0;n<=1;n++)for(int r=-span+1;r<=span;r++){
      int s=r-1,i=Id(n,r),j=Id(n-2,s);
      if(Math.Abs(r)<=K0&&Math.Abs(s)<=K0){
        long den=100000000L*Dist(r)*Dist(s);
        foreach(var x in b[i])foreach(var y in b[j])Sym(R,x.J,y.J,BCeil(amp*x.W*y.W,den));
      }else{
        long dd=2*r-1,den=100*Math.Abs(dd);
        YProd(i,j,amp,dd);YProd(j,i,amp,dd);
        foreach(var x in b[i])Sym(Rcoarse,j,x.J,BCeil(amp*x.W,den));
        foreach(var x in b[j])Sym(Rcoarse,i,x.J,BCeil(amp*x.W,den));
      }
    }
    for(int i=0;i<N;i++)foreach(var v in Y[i]){
      var z=v.Value;var a0=z.a*z.a+z.b*z.b;
      if(!a0.IsZero)AddR(R,i,v.Key.J,RootCeil((BigInteger)S*S*a0,z.d));
    }
    for(int i=0;i<N;i++)foreach(var v in R[i])
      if(!R[v.Key].TryGetValue(i,out var rev)||rev!=v.Value)throw new Exception("Vertical R symmetry");
    BigInteger Product(Dictionary<int,BigInteger> row,long[] x){
      BigInteger sum=0;foreach(var t in row)sum+=t.Value*x[t.Key];return sum;
    }
    var x0=Enumerable.Range(0,N).Select(i=>bs[Pair(Ni(i))]).ToArray();
    var x1=new long[N];
    for(int rep=0;rep<100;rep++){
      for(int i=0;i<N;i++){
        int k=Pair(Ni(i));long b0=bs[k];
        x1[i]=Math.Abs(Ri(i))>clamp?b0:3*b0/100+(long)(1000*Product(R[i],x0)/(g[k]*S));
      }
      (x0,x1)=(x1,x0);
    }
    long xmin=S;
    for(int i=0;i<N;i++)if(Math.Abs(Ri(i))<=span-2){
      long den=g[Pair(Ni(i))]*x0[i];
      if(x0[i]<=0||1000000000*Product(R[i],x0)>((BigInteger)ratioBound*S)*den)throw new Exception("Vertical local row");
      if(Math.Abs(Ri(i))==span-2&&1000000000*Product(Rcoarse[i],x0)>((BigInteger)coarseBound*S)*den)throw new Exception("Vertical exterior row");
      xmin=Math.Min(xmin,x0[i]);
    }
    return "Vertical "+theta+" verified. Minimum positive weight "+xmin+"/"+S;
  }
  public static string[] Replay(string[] rows,int jobs){
    int expected=1238, intervals=0, skipped=0;var list=new List<int[]>();
    foreach(string str in rows){
      if(String.IsNullOrWhiteSpace(str))continue;
      var v=str.Split(' ').Select(x=>Int32.Parse(x,CultureInfo.InvariantCulture)).ToArray();
      if(v.Length!=4||v[0]!=expected||v[1]<=v[0])throw new Exception("Noncontiguous rows: "+str);
      expected=v[1];
      if(v[2]<0){if(!Analytic(v[0],v[1]))throw new Exception("Analytic interval: "+str);skipped++;}
      else{list.Add(v);intervals++;}
    }
    if(expected<1259300)throw new Exception("Coverage below the analytic threshold");
    int nmax=0,pmax=0,numberDone=0;double pmin=Double.PositiveInfinity,wmin=Double.PositiveInfinity;
    object gate=new object();
    System.Threading.Tasks.Parallel.ForEach(list,new System.Threading.Tasks.ParallelOptions{MaxDegreeOfParallelism=jobs},v=>{
      string s=FastTest(v[0],v[1],v[2]/8,v[2]%8,v[3]);
      if(s.Length==0)throw new Exception("Inertia check at "+v[0]+" "+v[1]);
      var t=s.Split(' ');
      lock(gate){
        nmax=Math.Max(nmax,int.Parse(t[0],CultureInfo.InvariantCulture));
        pmax=Math.Max(pmax,int.Parse(t[1],CultureInfo.InvariantCulture));
        pmin=Math.Min(pmin,double.Parse(t[2],CultureInfo.InvariantCulture));
        wmin=Math.Min(wmin,double.Parse(t[3],CultureInfo.InvariantCulture));
        numberDone++;if(numberDone%1000==0)Console.WriteLine("Verified "+numberDone+" of "+list.Count+" inertia intervals");
      }
    });
    return new[]{"Coverage to "+expected,"Inertia intervals "+intervals,"Analytic subintervals "+skipped,
      "Maximum dimension "+nmax,"Maximum component "+pmax,"Minimum absolute pivot "+pmin.ToString("R",CultureInfo.InvariantCulture),
      "Minimum exterior interface bound "+wmin.ToString("R",CultureInfo.InvariantCulture)};
  }
}

'@
$embedded=@'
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
A8iOI1sFQwIA
'@
$bytes=[Convert]::FromBase64String($embedded)
$buf=[IO.MemoryStream]::new($bytes)
$gzip=[IO.Compression.GZipStream]::new($buf,[IO.Compression.CompressionMode]::Decompress)
$reader=[IO.StreamReader]::new($gzip)
$decoded=$reader.ReadToEnd()
$reader.Dispose()
$hash=[Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($decoded)))
if($hash -ne 'E50E28FA61F0A03EB19081182F99C4941A6732C9A1740200CBF5D2DFD1D0FA80'){throw 'Embedded interval data checksum mismatch'}
Add-Type -TypeDefinition $source
[A49Annulus]::VerifyVertical(7,11,15,12,48,31,999862,854594,[int[]]@(150,1287,102,400,100))
[A49Annulus]::VerifyVertical(6,10,8,4,47,30,990295,846259,[int[]]@(150,1160,171,700,40))
[A49Annulus]::Replay(($decoded -split '\r?\n'),$Workers)
