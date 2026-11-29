import struct
f32=lambda x:struct.unpack("f",struct.pack("f",x))[0]
N,B=64,1512000
u=[B]*N; f=[f32(B)]*N; u[0]+=15120; f[0]=f32(f[0]+15120)
s0=sum(u)
for _ in range(100000):
 nu=[(u[(i-1)%N]+4*u[i]+u[(i+1)%N])//6 for i in range(N)]; nu[0]+=sum(u)-sum(nu); u=nu
 f=[f32((f[(i-1)%N]+f32(4)*f[i]+f[(i+1)%N])/f32(6)) for i in range(N)]
print(f"100,000 steps | UNIQUANT 1512 drift: {sum(u)-s0} (EXACT) | float32 drift: {sum(f)-s0:.4f}")
