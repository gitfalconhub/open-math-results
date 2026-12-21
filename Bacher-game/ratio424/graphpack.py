from pathlib import Path
import sys

rows=[]
for line in sys.stdin:
    fields,bits=line.split(':')
    rows.append(fields+' '+str(int(bits.strip(),2)))

s="""import VerifyBook
namespace BCert.Ratio424
-- Untrusted generated finite table. All rows are checked against legal moves.
set_option maxHeartbeats 0
def decode (line : String) : List ℕ × Row :=
  match (line.splitOn " ").map (fun n => n.toNat?.getD 0) with
  | lo::stop::vals => (vals.dropLast, ⟨lo,stop,0,0,vals.getLast?.getD 0⟩)
  | _ => ([], ⟨0,0,0,0,0⟩)
def data : List String := [
"""
groups=[";".join(rows[i:i+300]) for i in range(0,len(rows),300)]
s+=',\n'.join('"'+r+'"' for r in groups)
s+="""]

def finiteRows := (data.flatMap (fun g => g.splitOn ";")).map decode
def graphBook : Book := Std.HashMap.ofList finiteRows
end BCert.Ratio424
"""
Path(__file__).with_name('GraphTable.lean').write_text(s)
