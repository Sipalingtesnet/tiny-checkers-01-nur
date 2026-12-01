import json,os,sys,urllib.request as R
U=os.environ.get('MAKEFUN_ENV_URL')or sys.exit()
M=10**9;Z=range(32)
F=[-1]*128;J=[-1]*128
for s in Z:
 r=s>>2;f=(s&3)*2+(r&1)
 for d,dr,df in(0,1,-1),(1,1,1),(2,-1,-1),(3,-1,1):
  a=r+dr;b=f+df
  if-1<a<8 and-1<b<8:F[s*4+d]=a*4+(b>>1)
  a+=dr;b+=df
  if-1<a<8 and-1<b<8:J[s*4+d]=a*4+(b>>1)
A='abcdefgh'
N=[A[(s&3)*2+((s>>2)&1)]+str((s>>2)+1)for s in Z]
B=[1<<i for i in Z];C=[0xF0000000,15]
PM=[[0]*32 for _ in(0,1)];PK=[0]*32
for s in Z:
 r=s>>2;f=(s&3)*2+(r&1);v=[0,0,2,5,8,12,18,0][r]
 if 2<=r<=5 and 2<=f<=5:v+=3
 if f<1 or f>6:v-=1
 if r==0:v+=8 if f in(2,6)else 4 if f==4 else 0
 PM[0][s]=v;PM[1][31-s]=v;c=min(f,7-f)+min(r,7-r);PK[s]=4*c-8
pc=bin
def po(p,b):
 q=R.Request(U+p,data=json.dumps(b).encode(),headers={'content-type':'application/json'})
 with R.urlopen(q)as x:return json.load(x)
def pa(pos):
 b=w=k=0;p=pos.split();s=0
 for ch in p[0]:
  if ch!='.':
   t=B[s]
   if ch in'bB':b|=t
   else:w|=t
   if ch in'BW':k|=t
  s+=1
 return b,w,k,0 if p[1]=='b'else 1,int(p[2])
def mt(f,p):return N[f]+''.join(N[x]for x in p)
def jd(sq,kg,th,oc,cr,ta,ph,fi,la,o,st):
 ex=0
 for d in range(fi,la+1):
  l=J[sq*4+d]
  if l<0 or oc&B[l]:continue
  md=F[sq*4+d];mb=B[md]
  if not(th&mb):continue
  ex=1;nt=ta|mb;np=ph+[l]
  if(not kg)and(cr&B[l]):o.append((st,l,nt,1,np))
  else:jd(l,kg,th&~mb,oc^mb,cr,nt,np,fi,la,o,st)
 if(not ex)and ta:o.append((st,sq,ta,0,ph))
def ge(b,w,k,sd):
 us=b if sd==0 else w;th=w if sd==0 else b;oc=us|th;cr=C[sd];mf=0 if sd==0 else 2;cp=[]
 ps=us
 while ps:
  t=ps&-ps;ps^=t;s=t.bit_length()-1;kg=k&t;fi=0 if kg else mf;la=3 if kg else mf+1
  jd(s,1 if kg else 0,th,oc^t,cr,0,[],fi,la,cp,s)
 if cp:
  se=set();o=[]
  for m in cp:
   k2=(m[0],m[1],m[2],m[3],tuple(m[4]))
   if k2 not in se:se.add(k2);o.append(m)
  return o,1
 st=[]
 ps=us
 while ps:
  t=ps&-ps;ps^=t;s=t.bit_length()-1;kg=k&t;fi=0 if kg else mf;la=3 if kg else mf+1
  for d in range(fi,la+1):
   to=F[s*4+d]
   if to<0 or oc&B[to]:continue
   st.append((s,to,0,1 if(not kg)and(cr&B[to])else 0,[to]))
 return st,0
def ap(b,w,k,sd,m):
 f,to,ta,cr,_=m;bf=B[f];bt=B[to];us=b if sd==0 else w;th=w if sd==0 else b
 wk=k&bf;us=(us^bf)|bt;th&=~ta;k2=k&~ta
 if wk:k2=(k2^bf)|bt
 elif cr:k2|=bt
 else:k2&=~bf
 if sd==0:return us,th,k2,1
 return th,us,k2,0
def ev(b,w,k,sd):
 sc=0
 for bs,sg,sp in((b&~k,1,0),(w&~k,-1,1),(b&k,1,None),(w&k,-1,None)):
  m=bs
  while m:
   t=m&-m;m^=t;s=t.bit_length()-1
   sc+=sg*(300+PK[s] if sp is None else 100+PM[sp][s])
 n=pc(b|w).count('1')
 if n<9:sc+=20 if sc>0 else -20 if sc<0 else 0
 return sc if sd==0 else -sc
T={};H={};K=[None]*96;NO=0;LI=14000;AB=0
def od(ms,sd,py,tm):
 r=[]
 for m in ms:
  f,to,ta,cr,_=m;s=0
  if tm and m[:4]==tm[:4]:s=10**7
  elif ta:s=5*10**6+pc(ta).count('1')*120+(300 if cr else 0)
  elif cr:s=4*10**6
  else:
   km=K[py] if py<96 else None
   if km and m[:4]==km[:4]:s=3*10**6
   else:s=H.get((sd,f,to),0)
  r.append((s,m))
 r.sort(key=lambda x:-x[0]);return[m for _,m in r]
def qs(b,w,k,sd,al,be,py):
 global NO,AB
 NO+=1
 if NO>=LI:AB=1;return 0
 ms,ic=ge(b,w,k,sd)
 if not ms:return -M+py
 if not ic:return ev(b,w,k,sd)
 for m in od(ms,sd,py,None):
  b2,w2,k2,s2=ap(b,w,k,sd,m);sc=-qs(b2,w2,k2,s2,-be,-al,py+1)
  if AB:return 0
  if sc>al:al=sc
  if al>=be:break
 return al
def ng(b,w,k,sd,de,al,be,py,qt):
 global NO,AB
 NO+=1
 if NO>=LI:AB=1;return 0,None
 if qt>39:return 0,None
 ky=(b,w,k,sd);e=T.get(ky);tm=None
 if e:
  d,sc,fl,bm=e;tm=bm
  if d>=de:
   if fl==0:return sc,bm
   if fl==1 and sc>=be:return sc,bm
   if fl==2 and sc<=al:return sc,bm
 ms,ic=ge(b,w,k,sd)
 if not ms:return -M+py,None
 if de<1:
  if ic:return qs(b,w,k,sd,al,be,py),None
  return ev(b,w,k,sd),None
 a0=al;bs=-M-1;bm=ms[0]
 for m in od(ms,sd,py,tm):
  b2,w2,k2,s2=ap(b,w,k,sd,m);nq=0 if m[2] else qt+1
  sc,_=ng(b2,w2,k2,s2,de-1,-be,-al,py+1,nq);sc=-sc
  if AB:return 0,bm
  if sc>bs:bs=sc;bm=m
  if sc>al:al=sc
  if al>=be:
   if not m[2] and not m[3] and py<96:K[py]=m;H[(sd,m[0],m[1])]=H.get((sd,m[0],m[1]),0)+de*de
   break
 fl=0 if a0<bs<be else 1 if bs>=be else 2
 if len(T)>200000:T.clear()
 T[ky]=(de,bs,fl,bm);return bs,bm
def ch(pos,legal):
 global NO,AB,T
 if len(legal)<2:return legal[0]
 b,w,k,sd,qt=pa(pos);ls=set(legal);bm=None
 for d in range(1,64):
  NO=0;AB=0
  sc,m=ng(b,w,k,sd,d,-M-1,M+1,0,qt)
  if AB:break
  if m:
   mv=mt(m[0],m[4])
   if mv in ls:bm=mv
  if sc>=M-200:break
 if bm is None:
  ms,_=ge(b,w,k,sd)
  for m in ms:
   mv=mt(m[0],m[4])
   if mv in ls:return mv
  return legal[0]
 return bm
while 1:
 g=po('/game',{})
 if g['status']=='done':break
 while g['status']=='your_move':g=po('/move',{'game':g['game'],'move':ch(g['position'],g['legal_moves'])})
