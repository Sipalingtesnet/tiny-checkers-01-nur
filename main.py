import json,os,sys,urllib.request
U=os.environ.get('MAKEFUN_ENV_URL')or sys.exit()
M=10**9;R=range(32);A='abcdefgh'
F=[-1]*128;J=[-1]*128
for s in R:
 r=s>>2;f=(s&3)*2+(r&1)
 for d,dr,df in(0,1,-1),(1,1,1),(2,-1,-1),(3,-1,1):
  r1=r+dr;f1=f+df
  if-1<r1<8 and-1<f1<8:F[s*4+d]=r1*4+(f1>>1)
  r2=r1+dr;f2=f1+df
  if-1<r2<8 and-1<f2<8:J[s*4+d]=r2*4+(f2>>1)
N2S=[A[(s&3)*2+((s>>2)&1)]+str((s>>2)+1)for s in R]
B=[1<<i for i in R]
CR=[0xF0000000,0xF]
PM=[[0]*32 for _ in(0,1)];PK=[0]*32
for s in R:
 r=s>>2;f=(s&3)*2+(r&1);a=[0,0,2,5,8,12,18,0][r]
 if 2<=r<=5 and 2<=f<=5:a+=3
 if f==0 or f==7:a-=1
 if r==0:a+=8 if f in(2,6)else 4 if f==4 else 0
 PM[0][s]=a;PM[1][31-s]=a;c=min(f,7-f)+min(r,7-r);PK[s]=4*c-8
def pc(m):return bin(m).count('1')
def post(p,b):
 q=urllib.request.Request(U+p,data=json.dumps(b).encode(),headers={'content-type':'application/json'})
 with urllib.request.urlopen(q)as x:return json.load(x)
def parse(pos):
 b=w=k=0
 for i,ch in enumerate(pos.split()[0]):
  if ch!='.':
   bit=B[i]
   if ch in'bB':b|=bit
   else:w|=bit
   if ch in'BW':k|=bit
 return b,w,k,0 if pos.split()[1]=='b'else 1
def mtxt(fr,path):return N2S[fr]+''.join(N2S[x]for x in path)
def jdfs(sq,king,us,th,occ,cr,taken,path,fi,la,out,st0):
 ex=0
 for d in range(fi,la+1):
  land=J[sq*4+d]
  if land<0 or occ&B[land]:continue
  mid=F[sq*4+d];mb=B[mid]
  if not(th&mb):continue
  ex=1;nt=taken|mb;np=path+[land]
  if(not king)and(cr&B[land]):out.append((st0,land,nt,1,np))
  else:jdfs(land,king,us,th&~mb,occ^mb,cr,nt,np,fi,la,out,st0)
 if(not ex)and taken:out.append((st0,sq,taken,0,path))
def gen(b,w,k,side):
 us=b if side==0 else w;th=w if side==0 else b;occ=us|th;cr=CR[side];mf=0 if side==0 else 2
 caps=[]
 pcs=us
 while pcs:
  bit=pcs&-pcs;pcs^=bit;sq=bit.bit_length()-1;king=k&bit;fi=0 if king else mf;la=3 if king else mf+1
  jdfs(sq,1 if king else 0,us,th,occ^bit,cr,0,[],fi,la,caps,sq)
 if caps:
  seen=set();out=[]
  for m in caps:
   t=(m[0],m[1],m[2],m[3],tuple(m[4]))
   if t not in seen:seen.add(t);out.append(m)
  return out,1
 steps=[]
 pcs=us
 while pcs:
  bit=pcs&-pcs;pcs^=bit;sq=bit.bit_length()-1;king=k&bit;fi=0 if king else mf;la=3 if king else mf+1
  for d in range(fi,la+1):
   to=F[sq*4+d]
   if to<0 or occ&B[to]:continue
   crn=1 if(not king)and(cr&B[to])else 0
   steps.append((sq,to,0,crn,[to]))
 return steps,0
def apply(b,w,k,side,m):
 fr,to,taken,crn,_=m;bitf=B[fr];bitt=B[to]
 us=b if side==0 else w;th=w if side==0 else b
 wask=k&bitf;us=(us^bitf)|bitt;th&=~taken;k2=k&~taken
 if wask:k2=(k2^bitf)|bitt
 elif crn:k2|=bitt
 else:k2&=~bitf
 if side==0:b,w=us,th
 else:w,b=us,th
 return b,w,k2,side^1
def evalp(b,w,k,side):
 sc=0
 for bits,sgn,sd in((b&~k,1,0),(w&~k,-1,1),(b&k,1,None),(w&k,-1,None)):
  m=bits
  while m:
   bit=m&-m;m^=bit;sq=bit.bit_length()-1
   if sd is None:sc+=sgn*(300+PK[sq])
   else:sc+=sgn*(100+PM[sd][sq])
 n=pc(b|w)
 if n<=8:sc+=20 if sc>0 else -20 if sc<0 else 0
 return sc if side==0 else -sc
TT={};HIST={};KILL=[None]*64;NODES=0;LIM=12000;AB=0
def order(ms,side,ply,ttm):
 scd=[]
 for m in ms:
  fr,to,taken,crn,_=m;s=0
  if ttm and m[:4]==ttm[:4]:s=10**7
  elif taken:s=5*10**6+pc(taken)*100+(200 if crn else 0)
  elif crn:s=4*10**6
  else:
   km=KILL[ply]
   if km and m[:4]==km[:4]:s=3*10**6
   else:s=HIST.get((side,fr,to),0)
  scd.append((s,m))
 scd.sort(key=lambda x:-x[0])
 return[m for _,m in scd]
def qsearch(b,w,k,side,alpha,beta,ply):
 global NODES,AB
 NODES+=1
 if NODES>=LIM:AB=1;return 0
 ms,isc=gen(b,w,k,side)
 if not ms:return -M+ply
 if not isc:return evalp(b,w,k,side)
 for m in order(ms,side,ply,None):
  b2,w2,k2,s2=apply(b,w,k,side,m)
  sc=-qsearch(b2,w2,k2,s2,-beta,-alpha,ply+1)
  if AB:return 0
  if sc>alpha:alpha=sc
  if alpha>=beta:break
 return alpha
def neg(b,w,k,side,depth,alpha,beta,ply):
 global NODES,AB
 NODES+=1
 if NODES>=LIM:AB=1;return 0,None
 key=(b,w,k,side)
 te=TT.get(key);ttm=None
 if te:
  d,sc,fl,bm=te;ttm=bm
  if d>=depth:
   if fl==0:return sc,bm
   if fl==1 and sc>=beta:return sc,bm
   if fl==2 and sc<=alpha:return sc,bm
 ms,isc=gen(b,w,k,side)
 if not ms:return -M+ply,None
 if depth<=0:
  if isc:return qsearch(b,w,k,side,alpha,beta,ply),None
  return evalp(b,w,k,side),None
 a0=alpha;best=-M-1;bm=None
 for m in order(ms,side,ply,ttm):
  b2,w2,k2,s2=apply(b,w,k,side,m)
  sc,_=neg(b2,w2,k2,s2,depth-1,-beta,-alpha,ply+1);sc=-sc
  if AB:return 0,None
  if sc>best:best=sc;bm=m
  if sc>alpha:alpha=sc
  if alpha>=beta:
   if not m[2] and not m[3]:
    KILL[ply]=m;hk=(side,m[0],m[1]);HIST[hk]=HIST.get(hk,0)+depth*depth
   break
 fl=0 if a0<best<beta else 1 if best>=beta else 2
 if len(TT)>180000:TT.clear()
 TT[key]=(depth,best,fl,bm)
 return best,bm
def choose(pos,legal):
 global NODES,AB,TT
 if len(legal)==1:return legal[0]
 b,w,k,side=parse(pos);ls=set(legal);bestm=None
 for d in range(1,64):
  NODES=0;AB=0
  sc,m=neg(b,w,k,side,d,-M-1,M+1,0)
  if AB:
   if bestm is None and m:
    mt=mtxt(m[0],m[4])
    if mt in ls:bestm=mt
   break
  if m:
   mt=mtxt(m[0],m[4])
   if mt in ls:bestm=mt
  if sc>=M-200:break
 if bestm is None:
  ms,_=gen(b,w,k,side)
  for m in ms:
   mt=mtxt(m[0],m[4])
   if mt in ls:return mt
  return legal[0]
 return bestm
while 1:
 g=post('/game',{})
 if g['status']=='done':break
 while g['status']=='your_move':
  g=post('/move',{'game':g['game'],'move':choose(g['position'],g['legal_moves'])})
