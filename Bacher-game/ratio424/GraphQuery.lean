import RatioQuery
import GraphProof

/- With the exact single-extension theorem, 165 triples suffice to bound
   simultaneous additions. Each is rejected by at least one nonempty subset. -/
namespace BCert.Ratio424

set_option maxHeartbeats 1000000

theorem no_triple (i j k : ℕ) (hi : 0<i) (hij : i<j) (hjk : j<k) (hk : k<12) :
    ¬ Good (members (triple i j k)) := by
  intro g
  have nd : (triple i j k).Nodup := by simp [triple]; omega
  have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp graph_check
    i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega))) k (List.mem_range.mpr hk)
  simp [obstruction,hi,hij,hjk,List.any_eq_true] at c
  obtain ⟨t,sub,ne,eq⟩ := c
  obtain ⟨L,law⟩ := exists_game
  have win := needed g nd sub ne L law
  exact Bool.noConfusion ((peek_sound law graph_valid eq).mp win)

theorem index (S : Set ℕ) (g : Good S) (d : ℕ) (hd : 0<d)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S)
    (z : ℕ) (hz : z ∈ S) (pos : 0<z) (fresh : z≠d*24) (div : d*3 ∣ z) :
    ∃ i : ℕ, 0<i ∧ i<12 ∧ z=d*(48*i) := by
  obtain ⟨r,rfl⟩ := div
  rw [Nat.mul_assoc] at hz pos fresh ⊢
  have px : 0<3*r := Nat.pos_of_ne_zero (by intro e; simp [e] at pos)
  have ne : 3*r≠24 := fun e => fresh (congrArg (d*·) e)
  have hf : 3*r ∉ start := by simp [start];omega
  have sub : members (((3*r)::start).map (d*·)) ⊆ S := by
    intro y hy
    simp [members,start] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> assumption
  have gg : Good (members (((3*r)::start).map (d*·))) :=
    fun L law U n inc => g L law U n (Set.Subset.trans inc sub)
  have ok := (scaled_extension d _ hd px hf).mp gg
  unfold allowed at ok
  refine ⟨(3*r)/48, by omega, by omega, congrArg (d*·) ?_⟩
  omega

/-- A good set containing d, 4d, 24d admits at most two further positive multiples
    of 3d. There is no chain hypothesis on the original set or the additions. -/
theorem two_more (S : Set ℕ) (g : Good S) (d : ℕ) (hd : 0<d)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S)
    (x y z : ℕ) (px : 0<x) (xy : x<y) (yz : y<z)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (fx : x≠d*24) (fy : y≠d*24) (fz : z≠d*24)
    (dx : d*3 ∣ x) (dy : d*3 ∣ y) (dz : d*3 ∣ z) : False := by
  obtain ⟨i,hi,_,rfl⟩ := index S g d hd h1 h4 h24 x hx px fx dx
  obtain ⟨j,_,_,rfl⟩ := index S g d hd h1 h4 h24 y hy (by omega) fy dy
  obtain ⟨k,_,hk,rfl⟩ := index S g d hd h1 h4 h24 z hz (by omega) fz dz
  have ij : i < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left xy)
  have jk : j < k := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left yz)
  have sub : members ((triple i j k).map (d*·)) ⊆ S := by
    intro w hw
    simp [members,triple] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have gg : Good (members ((triple i j k).map (d*·))) :=
    fun L law U n inc => g L law U n (Set.Subset.trans inc sub)
  have nd : (triple i j k).Nodup := by simp [triple];omega
  exact no_triple i j k hi ij jk hk ((goodScaled _ nd hd).mp gg)

def exampleList : List ℕ := [96,48,24,4,1]

def testSub (t : List ℕ) : Bool :=
  if t=[] then true else
  let a := t.getLast?.getD 0
  let q := t.map (· / a)
  decide (0<a) && (q.map (a*·) == t) && (peek graphBook q == some true)

theorem sharpCheck : (exampleList.sublists.all testSub) = true := by native_decide

/-- The two further multiples can be 48d and 96d. -/
theorem sharp (d : ℕ) (hd : 0<d) : Good (members (exampleList.map (d*·))) := by
  have nd : exampleList.Nodup := by decide
  apply (goodScaled _ nd hd).mpr
  refine fromSublists nd ?_
  intro t sub ne L law
  have ok := List.all_eq_true.mp sharpCheck t (List.mem_sublists.mpr sub)
  simp only [testSub,if_neg ne,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨pos,eq⟩,val⟩ := ok
  have win := (peek_sound law graph_valid val).mpr rfl
  have large := (BacherScaling.scale_iff pos law _).mpr win
  rw [Multiset.map_coe,eq] at large
  exact large

#print axioms sharp
#print axioms no_triple
#print axioms index
#print axioms two_more
end BCert.Ratio424
