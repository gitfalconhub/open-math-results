from pathlib import Path
from verify46 import game
import sys
sys.setrecursionlimit(4096)
cores=[(),(3,),(18,)]+[(3,3*j) for j in range(1,7)]
def row(c):
    mask=sum(int(game(*c,n))<<n for n in range(1,223))
    return f"  | {list(reversed(c))} => some {hex(mask)}"
mask=0
for z in range(1,19):
 for y in range(z+1):
  for x in range(min(y,3)+1):
   mask|=int(game(*(n for n in (x,y,z) if n)))<<((z*19+y)*4+x)
out="""import VerifyBook
namespace BCert.Six
def smallBits : ℕ := """+hex(mask)+"""
def data : List ℕ → Option ℕ
"""+'\n'.join(map(row,cores))+"""
  | _ => none
end BCert.Six
"""
Path(__file__).with_name("SixBits.lean").write_text(out)
