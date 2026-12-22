import OffRows

/- All fresh heaps for the pair {6,20}, including the odd (off-grid)
   inputs. The table is least both in period and in tail threshold. -/
namespace BCert.OffGrid
open Multiset
open PairWindow (pair)

def Admits (n : ℕ) := Good (members [n,20,6])

private theorem single {L : Set Pos} (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

private def oddMask (q : ℕ) : Bool := P 10 q && P 3 q && T 10 q

theorem odd {q : ℕ} (hq : 10≤q) : Admits (2*q+1) ↔ oddMask q = true := by
  obtain ⟨L,law⟩ := exists_game
  have f : 2*q+1 ∉ [20,6] := by simp;omega
  have seed : Good (members [20,6]) := OddGood.base law (by decide : 0<2)
    (by decide : 10%6=4)
  have r : Row 10 := by unfold Row; decide
  have s : Side 10 := by unfold Side; decide
  have t : Side 3 := by unfold Side; decide
  unfold Admits oddMask
  rw [extension_tests law [20,6] (by decide) f,
    show [20,6].sublists = [[],[20],[6],[20,6]] from rfl]
  simp only [List.forall_mem_cons,Bool.and_eq_true,←pair_out law s q,
    ←pair_out law t q,←triple_out law r q]
  constructor
  · rintro ⟨_,_,a,b,c,_⟩
    exact ⟨⟨a,b⟩,c⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨seed,single law _,a,b,c,by simp⟩

private def evenMask (q : ℕ) : Bool :=
  decide (q%60=0 ∨ q%60=18 ∨ q%60=40 ∨ q%60=58)

/-- Bit r records the decision on the residue r modulo 240. -/
def table (n : ℕ) : Bool :=
  (0x10000800010000800a001008000001100008020100008008001008000001 : ℕ).testBit (n%240)

private theorem table_same {x y : ℕ} (eq : x%240=y%240) : table x = table y := by
  unfold table
  rw [eq]

private def test (q : ℕ) : Bool :=
  (evenMask q == table (2*q)) && (oddMask q == table (2*q+1))

set_option maxRecDepth 4096 in
private theorem match_table {q : ℕ} (hq : 20<q) :
    evenMask q = table (2*q) ∧ oddMask q = table (2*q+1) := by
  suffices test q = true by simpa only [test,Bool.and_eq_true,beq_iff_eq] using this
  apply OddGood.Small.cover (f:=test) (s:=40) (p:=120) (by decide) (by decide) _ _ hq
  · decide +kernel
  intro j hj
  unfold test oddMask evenMask
  rw [periodicT 10 hj,periodicP,periodicP,show (j+120)%60=j%60 by omega,
    table_same (show 2*(j+120)%240=2*j%240 by omega),
    table_same (show (2*(j+120)+1)%240=(2*j+1)%240 by omega)]

theorem exact_table {n : ℕ} (hn : 42≤n) : Good (members [n,20,6]) ↔ table n = true := by
  obtain ⟨e,o⟩ := match_table (q:=n/2) (by omega)
  by_cases h : n%2=0
  · have even : Good (members [2*(n/2),20,6]) ↔ evenMask (n/2) = true := by
      unfold evenMask
      rw [decide_eq_true_eq]
      exact OddGood.Small.ten (by decide : 0<2) (by omega : 10<n/2)
    rw [e,show 2*(n/2)=n by omega] at even
    exact even
  have off := odd (q:=n/2) (by omega)
  rw [o,show 2*(n/2)+1=n by omega] at off
  exact off

theorem witness (j : ℕ) : Good (members [169+240*j,20,6]) ∧
    ¬ Good (members [169+240*j+120,20,6]) := by
  rw [exact_table (by omega : 42≤169+240*j),exact_table (by omega : 42≤169+240*j+120),
    table_same (show (169+240*j)%240=169%240 by omega),
    table_same (show (169+240*j+120)%240=289%240 by omega)]
  decide

private def disjoint (i : ℕ) : Bool := !(table i && table (169+i))

set_option maxRecDepth 4096 in
private theorem unique_shift {i : ℕ} (hi : i<240) (a : table i = true)
    (b : table (169+i) = true) : i=0 := by
  by_contra ne
  have ok : (List.range' 1 239).all disjoint = true := by decide +kernel
  have member : i ∈ List.range' 1 239 := memRange (by omega) (by omega)
  have bad := List.all_eq_true.mp ok i member
  simp [disjoint,a,b] at bad

theorem least (p : ℕ) :
    (∃ N, ∀ n≥N, Good (members [n+p,20,6]) ↔ Good (members [n,20,6])) ↔ 240 ∣ p := by
  constructor
  · rintro ⟨N,per⟩
    have move (x : ℕ) (good : table x = true) : table (x+p%240) = true := by
      let z := x+240*(N+1)
      have h : 42≤z ∧ N≤z := by unfold z;omega
      have e := per z h.2
      rw [exact_table (by omega : 42≤z+p),exact_table h.1,
        table_same (show (z+p)%240=(x+p%240)%240 by unfold z;omega),
        table_same (show z%240=x%240 by unfold z;omega)] at e
      exact e.mpr good
    exact Nat.dvd_of_mod_eq_zero (unique_shift (Nat.mod_lt _ (by decide : 0<240))
      (by simpa only [Nat.zero_add] using move 0 (by decide)) (move 169 (by decide)))
  · rintro ⟨i,rfl⟩
    refine ⟨42,fun n hn => ?_⟩
    rw [exact_table (by omega : 42≤n+240*i),exact_table hn,
      table_same (show (n+240*i)%240=n%240 by omega)]

theorem sharp_start {p N : ℕ} (hp : 0<p)
    (per : ∀ n≥N, Good (members [n+p,20,6]) ↔ Good (members [n,20,6])) : 42≤N := by
  by_contra early
  obtain ⟨i,rfl⟩ := (least p).mp ⟨N,per⟩
  have yes : Good (members [41,20,6]) := (odd (q:=20) (by decide)).mpr (by decide)
  have h := (per 41 (by omega)).mpr yes
  rw [exact_table (by omega : 42≤41+240*i),
    table_same (show (41+240*i)%240=41%240 by omega)] at h
  exact (by decide : table 41 ≠ true) h

#print axioms exact_table
#print axioms witness
#print axioms least
#print axioms sharp_start
end BCert.OffGrid
