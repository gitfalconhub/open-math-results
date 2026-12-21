import AllSeeds
import Reflect

/- Exact extensions of a doubled pair in Roland Bacher's game, MO 401753.
   See Rows and AllSeeds for the general periodicity result and its sources. -/
namespace BCert.DoublePeriod
open Multiset
open PairWindow (pair)

variable {L : Set Pos} {p z : ℕ}

def repeated (p z : ℕ) : Pos := z ::ₘ p ::ₘ p ::ₘ 0
def triple (p z : ℕ) : Pos := z ::ₘ (2*p) ::ₘ p ::ₘ 0

private theorem high_iff (law : IsPSet L) (c : List ℕ) (hc : ∀ x ∈ c, 0<x)
    (big : ∀ x ∈ c, x<z) (hz : 0<z) :
    (↑(z::c) : Pos) ∈ L ↔
      (∀ q ∈ children c, (↑(z::q) : Pos) ∉ L) ∧
      (∀ x ∈ c, (↑((z-x)::c) : Pos) ∉ L) := by
  rw [law]
  constructor
  · intro H
    exact ⟨fun q hq => H _ ((large_moves z c hc big hz _).mpr (Or.inl ⟨q,hq,rfl⟩)),
      fun x hx => H _ ((large_moves z c hc big hz _).mpr (Or.inr ⟨x,hx,rfl⟩))⟩
  · rintro ⟨H,K⟩ t m
    rcases (large_moves z c hc big hz t).mp m with ⟨q,hq,rfl⟩ | ⟨x,hx,rfl⟩
    · exact H q hq
    exact K x hx

private theorem no_repeated (law : IsPSet L) (hp : 0<p) (h : pair z p ∈ L) :
    repeated p z ∉ L := by
  intro bad
  apply (law _).mp bad _ _ h
  refine ⟨p,p,le_cons_self _ z,hp,le_rfl,?_⟩
  unfold repeated pair
  rw [if_pos rfl,cons_swap z p (p ::ₘ 0),erase_cons_head]

private theorem no_triple (law : IsPSet L) (hp : 0<p) (h : repeated p z ∈ L) :
    triple p z ∉ L := by
  intro bad
  apply (law _).mp bad _ _ h
  refine ⟨2*p,p,le_cons_self _ z,hp,by omega,?_⟩
  unfold repeated triple
  rw [if_neg (by omega),cons_swap z (2*p),erase_cons_head,show 2*p-p=p by omega,cons_swap z p]

private theorem repeated_shift (law : IsPSet L) (hp : 0<p) (hz : 0<z) :
    repeated p (z+p) ∈ L ↔ pair z p ∈ L := by
  have A := high_iff (z:=z+p) law [p,p] (by simp [hp]) (by simp [hz]) (by omega)
  simp [children,picks,play] at A
  change repeated p (z+p) ∈ L ↔ pair (z+p) p ∉ L ∧ repeated p z ∉ L at A
  rw [A,PairWindow.subtract law z p hz hp]
  exact ⟨fun h => not_not.mp h.1,fun h => ⟨not_not.mpr h,no_repeated law hp h⟩⟩

theorem triple_shift (law : IsPSet L) (hp : 0<p) (hz : 0<z) :
    triple p (z+2*p) ∈ L ↔ pair z p ∈ L ∧ triple p z ∉ L := by
  have A := high_iff (z:=z+2*p) law [2*p,p]
    (by simp [hp]) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega) (by omega)
  have lt : p<2*p := by omega
  simp [children,picks,play,lt.ne',max_eq_left lt.le,min_eq_right lt.le,
    show 2*p-p=p by omega,show z+2*p-p=z+p by omega] at A
  change triple p (z+2*p) ∈ L ↔ repeated p (z+2*p) ∉ L ∧
    triple p z ∉ L ∧ triple p (z+p) ∉ L at A
  have B := repeated_shift law hp (show 0<z+p by omega)
  rw [show z+p+p=z+2*p by omega,PairWindow.subtract law z p hz hp] at B
  rw [A,B]
  exact ⟨fun h => ⟨not_not.mp h.1,h.2.1⟩,
    fun h => ⟨not_not.mpr h.1,h.2,no_triple law hp ((repeated_shift law hp hz).mpr h.1)⟩⟩


private theorem one_heap (law : IsPSet L) (hz : 0<z) : (↑[z] : Pos) ∈ L := by
  rw [law]
  intro t m
  obtain ⟨q,hq,_⟩ := (move_iff [z] (by simpa) t).mp m
  simp [children,picks] at hq

private theorem double_pair (law : IsPSet L) (hp : 0<p) : pair (2*p) p ∈ L := by
  rw [two_mul,PairWindow.subtract law p p hp hp]
  exact PairWindow.diag law _ hp

private theorem seed_good (law : IsPSet L) (hp : 0<p) : Good (members [2*p,p]) := by
  have empty : Good (members []) := by
    intro K _ U hn sub
    obtain ⟨x,hx⟩ := hn
    have := sub hx
    simp [members] at this
  have one : Good (members [p]) := by
    rw [extension_tests law [] (by simp) (by simp)]
    exact ⟨empty,by simpa using one_heap law hp⟩
  rw [extension_tests law [p] (by simp) (by simp;omega)]
  refine ⟨one,?_⟩
  intro t ht
  change t ∈ [[],[p]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact one_heap law (by omega)
  · exact double_pair law hp

/-- The new element must be fresh. Otherwise the set is just the original seed. -/
def Allows (p z : ℕ) : Prop := z ∉ [2*p,p] ∧ Good (members [z,2*p,p])

theorem allows_iff (law : IsPSet L) (hp : 0<p) (hz : 0<z) :
    Allows p z ↔ pair z p ∈ L ∧ pair z (2*p) ∈ L ∧ triple p z ∈ L := by
  have nd : [2*p,p].Nodup := by simp;omega
  constructor
  · rintro ⟨fresh,g⟩
    have C := ((extension_tests law [2*p,p] nd fresh).mp g).2
    change ∀ c ∈ [[],[2*p],[p],[2*p,p]], (↑(z::c) : Pos) ∈ L at C
    exact ⟨C [p] (by simp),C [2*p] (by simp),C [2*p,p] (by simp)⟩
  · rintro ⟨A,B,C⟩
    have fresh : z ∉ [2*p,p] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · exact PairWindow.diag law _ (by omega) B
      · exact PairWindow.diag law _ (by omega) A
    refine ⟨fresh,(extension_tests law [2*p,p] nd fresh).mpr ⟨seed_good law hp,?_⟩⟩
    intro t ht
    change t ∈ [[],[2*p],[p],[2*p,p]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact one_heap law hz
    · exact B
    · exact A
    · exact C

theorem triple_twice (law : IsPSet L) (hp : 0<p) (hz : 0<z) :
    triple p (z+4*p) ∈ L ↔ pair z p ∈ L ∧ triple p z ∈ L := by
  have M := PairWindow.shift_pair law hp hz 1
  rw [mul_one] at M
  rw [show z+4*p=z+2*p+2*p by omega,triple_shift law hp (by omega),M,triple_shift law hp hz]
  tauto

theorem pure_period (hp : 0<p) (hz : 0<z) : Allows p (z+4*p) ↔ Allows p z := by
  obtain ⟨L,law⟩ := exists_game
  have A := PairWindow.shift_pair law hp hz 2
  have B := PairWindow.shift_pair law (show 0<2*p by omega) hz 1
  rw [show 2*p*2=4*p by omega] at A
  rw [show 2*(2*p)*1=4*p by omega] at B
  rw [allows_iff law hp (by omega),allows_iff law hp hz,A,B,triple_twice law hp hz]
  tauto

theorem first_multiple (hp : 0<p) : Allows p (4*p) := by
  obtain ⟨L,law⟩ := exists_game
  have E := double_pair law hp
  have A := (PairWindow.shift_pair law hp (show 0<2*p by omega) 1).mpr E
  rw [show 2*p+2*p*1=4*p by omega] at A
  have B := double_pair law (show 0<2*p by omega)
  rw [show 2*(2*p)=4*p by omega] at B
  refine (allows_iff law hp (by omega)).mpr ⟨A,B,?_⟩
  rw [show 4*p=2*p+2*p by omega,triple_shift law hp (by omega)]
  refine ⟨E,?_⟩
  intro bad
  apply (law _).mp bad _ _ E
  refine ⟨2*p,2*p,cons_le_cons _ (cons_le_cons _ (zero_le _)),by omega,le_rfl,?_⟩
  unfold triple pair
  rw [if_pos rfl,erase_cons_head]

theorem shifts (hp : 0<p) (hz : 0<z) (k : ℕ) :
    Allows p (z+4*p*k) ↔ Allows p z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pure_period hp (by omega),ih]

/-- Every eventual period is a multiple of 4p, and 4p already works
    on the entire positive domain. -/
theorem period_iff (hp : 0<p) (m : ℕ) :
    (∃ N, ∀ z ≥ N, Allows p (z+m) ↔ Allows p z) ↔ 4*p ∣ m := by
  constructor
  · rintro ⟨N,F⟩
    obtain ⟨L,law⟩ := exists_game
    let x := 4*p+4*p*N
    have big : N<x := by
      have h := Nat.mul_le_mul_right N (show 1≤4*p by omega)
      unfold x
      omega
    have yes : Allows p x := (shifts hp (by omega) N).mpr (first_multiple hp)
    have d : 2*(2*p) ∣ x := by
      rw [show 2*(2*p)=4*p by omega]
      exact Nat.dvd_add (dvd_refl _) (dvd_mul_right _ _)
    have all (k : ℕ) : Allows p (x+m*k) := by
      induction k with
      | zero => simpa using yes
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,F _ (by omega)];exact ih
    rw [show 4*p=2*(2*p) by omega]
    apply PairWindow.aligned law (S:={2*p}) (x:=x) (by simp;omega) (by omega)
      (by simpa using d) _ (2*p) (by simp)
    intro k a ha
    rw [Finset.mem_singleton] at ha
    rw [ha]
    exact ((allows_iff law hp (by omega)).mp (all k)).2.1
  · rintro ⟨k,rfl⟩
    exact ⟨1,fun _ hz => shifts hp hz k⟩

#print axioms triple_shift
#print axioms triple_twice
#print axioms allows_iff
#print axioms pure_period
#print axioms first_multiple
#print axioms period_iff
end BCert.DoublePeriod
