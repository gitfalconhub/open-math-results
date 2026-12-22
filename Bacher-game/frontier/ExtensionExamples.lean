import PatternLink
import SingleBuild
import SingleFrontier

/- Three exact examples. See snowmanonice, Left to Solve note 1075792,
   for the prior four-set result involving 2, 4, 8 and 17. -/
namespace BCert.Single.Examples

def early65 : List ℕ := [2,8,10,16,18,25,26,33,35,41,43,66,74,107,113,154,163,169,171,176,185,193,233,240,243,259,264,267,299,306,314,315,322,323,339,352,363,370,376,378,392,394,400,408,416,418,448,456,464,472]
def later65 : List ℕ := [2,10,18,26,58,66,74,82,130,138,146,154,162,170,210,218,226,266,282,290,306,314,322,330,338,346,354,370,378,394,418,482,506]
def early83 : List ℕ := [17,27,59,66,114,131,170,171,179,194,210,211,225,234,242,250,251,257,258,265,275,280,283,291,297,312,313,331,336,337,344,345,347,353,360,370,376,377,400,402,408,410,416,424,433,434,441,449,456,457,464,489,496,497,536,560,568,576,600,616]

def mask (s : List ℕ) : ℕ := s.foldl (fun z i => z ||| (1 <<< i)) 0
def at17 : Pattern := ⟨[17,4,2],9,1,256,0,186,136⟩
def at65 : Pattern := ⟨[65,4],473,520,mask early65,mask later65,700,520⟩
def at83 : Pattern := ⟨[83,4],617,1,mask early83,0,900,664⟩

def grid (b : Book) (e : Pattern) : Stride.Grid :=
  e.seed.sublists.foldl (fun g c =>
    Stride.Build.visit b 1 1 83 (e.first+e.width) (c.sum+1) c g) {}

def verify (b : Book) (e : Pattern) :=
  e.sharp && decide e.seed.Nodup && test b e.seed true &&
    Pattern.conforms b (grid b e) 83 e

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem examples : ∃ b, valid b 0=true ∧ verify b at17=true ∧
    verify b at65=true ∧ verify b at83=true := by
  exact ⟨Build.box 83 4 2 84,by native_decide⟩

theorem detail :
    early83.Nodup ∧ early83.length=60 ∧ 616 ∈ early83 ∧
    (∀ x ∈ early83, 0 < x ∧ x ≤ 616) ∧
    (∀ x ∈ List.range 617, (mask early83).testBit x=true ↔ x ∈ early83) ∧
    early65.Nodup ∧ later65.Nodup ∧ early65.length=50 ∧ later65.length=33 ∧
    (∀ x ∈ List.range 473, (mask early65).testBit x=true ↔ x ∈ early65) ∧
    (∀ x ∈ List.range 520, (mask later65).testBit x=true ↔ x ∈ later65) ∧
    (∀ x ∈ later65, x < 520 ∧ x%8=2) ∧ 2 ∈ later65 := by
  native_decide

private theorem rule {e : Pattern} {b : Book}
    (hb : valid b 0=true) (h : verify b e=true) :
    Good (members e.seed) ∧ e.Exact ∧ e.Optimal := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  have good := (correct hb h.1.1.2 h.1.2).mpr rfl
  have ex := Pattern.exact_of_check hb good h.2
  exact ⟨good,ex,Pattern.minimal ex h.1.1.1⟩

theorem results : (Good (members at17.seed) ∧ at17.Exact ∧ at17.Optimal) ∧
    (Good (members at65.seed) ∧ at65.Exact ∧ at65.Optimal) ∧
    (Good (members at83.seed) ∧ at83.Exact ∧ at83.Optimal) := by
  obtain ⟨b,h,i,j,k⟩ := examples
  exact ⟨rule h i,rule h j,rule h k⟩

#print axioms examples
#print axioms detail
#print axioms results
end BCert.Single.Examples
