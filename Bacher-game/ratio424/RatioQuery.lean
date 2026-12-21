import RatioProof
import UniqueExtension
import Scaling
import Mathlib.Data.Finset.Range

/- Uses the existing BCert verifier. The seed is 1,4,24 and additions are arbitrary.
   No hypothesis on differences or divisibility of further numbers is imposed. -/

namespace BCert.Ratio424
open Multiset

set_option maxHeartbeats 1000000

private theorem cutoff_eq : cutoff = 578 := rfl

theorem allTail (x : ℕ) (big : cutoff ≤ x) : tail x = true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases lt : x < cutoff+110880
    · exact List.all_eq_true.mp block x (memRange big lt)
    let y := x-110880
    have hy : cutoff ≤ y := by dsimp [y]; omega
    have e : y+110880=x := by dsimp [y]; omega
    have old := ih y (by omega) hy
    have same : allowed x ↔ allowed y := by
      have B := cutoff_eq
      unfold allowed
      omega
    have equal (c : List ℕ) (hc : c ∈ start.sublists) :
        readAt book c x = readAt book c y := by
      rw [←e]
      have readyC := List.all_eq_true.mp readyAll c hc
      simpa only [sample,Nat.sub_zero] using shiftSample (x:=y) (e:=(c,0)) readyC hy
    by_cases a : allowed y
    · simp only [tail,if_pos a,if_pos (same.mpr a), List.all_eq_true] at old ⊢
      exact fun c h => by rw [equal c h];exact old c h
    · simp only [tail,if_neg a,if_neg (mt same.mp a), List.any_eq_true] at old ⊢
      obtain ⟨c,hc,eq⟩ := old
      exact ⟨c,hc,by rw [equal c hc];exact eq⟩

theorem fromSublists {s : List ℕ} (nd : s.Nodup)
    (test : ∀ t : List ℕ, t.Sublist s → t ≠ [] → ∀ L : Set Pos, IsPSet L → (↑t : Pos) ∈ L) :
    Good (members s) := by
  intro L law U hn hU
  let t := s.filter fun x => decide (x ∈ U)
  have sub : t.Sublist s := List.filter_sublist
  have eq : (↑t : Pos) = U.val := by
    apply le_antisymm
    · rw [le_iff_subset (coe_nodup.mpr (nd.sublist sub))]
      intro x h
      exact of_decide_eq_true (List.mem_filter.mp (mem_coe.mp h)).2
    · rw [le_iff_subset U.nodup]
      intro x h
      exact mem_coe.mpr (List.mem_filter.mpr ⟨hU h,decide_eq_true h⟩)
  have ne : t ≠ [] := by
    intro he
    obtain ⟨x,hx⟩ := hn
    change x ∈ U.val at hx
    rw [←eq,he] at hx
    simp at hx
  rw [←eq]
  exact test t sub ne L law

theorem smallPass {x : ℕ} (pos : 0<x) (fresh : x ∉ start)
    (lt : x < cutoff) (yes : allowed x) : Good (members (x::start)) := by
  have info := List.all_eq_true.mp initial x (List.mem_range.mpr lt)
  simp [certified,pos.ne',fresh,yes,List.all_eq_true] at info
  refine fromSublists (List.nodup_cons.mpr ⟨fresh,by decide⟩) ?_
  intro t sub ne L law
  have ht := info t sub
  simp [ne] at ht
  exact (peek_sound law verified ht).mpr rfl

theorem seedGood : Good (members start) := by
  have G := smallPass (x:=2) (by decide) (by decide) (by decide) (by decide)
  intro L law U ne subset
  exact G L law U ne (fun _ m => List.mem_cons.mpr (.inr (subset m)))

theorem extension (x : ℕ) (pos : 0<x) (fresh : x ∉ start) :
    Good (members (x::start)) ↔ allowed x := by
  have nd : (x::start).Nodup := List.nodup_cons.mpr ⟨fresh,by decide⟩
  constructor
  · intro g
    by_contra no
    obtain ⟨L,law⟩ := exists_game
    by_cases lt : x < cutoff
    · have h := List.all_eq_true.mp initial x (List.mem_range.mpr lt)
      simp [certified,pos.ne',fresh,no,List.any_eq_true] at h
      obtain ⟨t,sub,ne,eq⟩ := h
      have win := needed g nd sub ne L law
      exact Bool.noConfusion ((peek_sound law verified eq).mp win)
    · have h := allTail x (by omega)
      simp only [tail,if_neg no,List.any_eq_true,List.mem_sublists,beq_iff_eq] at h
      obtain ⟨c,sub,eq⟩ := h
      have win := needed g nd (sub.cons_cons x) (by simp) L law
      exact Bool.noConfusion ((sound law verified _ x c false rfl eq).mp win)
  · intro yes
    by_cases lt : x < cutoff
    · exact smallPass pos fresh lt yes
    have h := allTail x (by omega)
    simp only [tail,if_pos yes,List.all_eq_true,List.mem_sublists,beq_iff_eq] at h
    refine fromSublists nd ?_
    intro t sub ne L law
    cases sub with
    | cons _ sub => exact needed seedGood (by decide) sub ne L law
    | cons_cons _ sub => exact (sound law verified _ x _ true rfl (h _ sub)).mpr rfl

theorem multiple (r : ℕ) (pos : 0<r) :
    Good (members (48*r::start)) ↔ r≤11 := by
  have fresh : 48*r ∉ start := by simp [start];omega
  rw [extension _ (by omega) fresh]
  unfold allowed
  omega

theorem goodScaled (s : List ℕ) (nd : s.Nodup) {d : ℕ} (hd : 0<d) :
    Good (members (s.map (d * ·))) ↔ Good (members s) := by
  have inj : Function.Injective (d*·) := fun _ _ h => Nat.mul_left_cancel hd h
  have md := nd.map inj
  constructor
  · intro g
    refine fromSublists nd ?_
    intro t ht ne L law
    have hne : t.map (d*·) ≠ [] := by simpa using ne
    have hg := needed g md (ht.map (d * ·)) hne L law
    rw [←Multiset.map_coe] at hg
    exact (BacherScaling.scale_iff hd law _).mp hg
  · intro g
    refine fromSublists md ?_
    intro t ht ne L law
    obtain ⟨q,hq,rfl⟩ := List.sublist_map_iff.mp ht
    have nq : q ≠ [] := by simpa using ne
    rw [←Multiset.map_coe]
    exact (BacherScaling.scale_iff hd law _).mpr (needed g nd hq nq L law)

theorem scaled_extension (d x : ℕ) (hd : 0<d) (pos : 0<x) (fresh : x ∉ start) :
    Good (members ((x::start).map (d*·))) ↔ allowed x :=
  (goodScaled _ (List.nodup_cons.mpr ⟨fresh,by decide⟩) hd).trans (extension x pos fresh)

theorem strongShape (S : Set ℕ) (g : Good S) (d : ℕ) (hd : 0<d)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S) (x : ℕ) (hx : d*x ∈ S)
    (large : 528 < x) : x%6=2 := by
  have sub : members ((x::start).map (d*·)) ⊆ S := by
    intro y hy
    simp [members,start] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> assumption
  have gg : Good (members ((x::start).map (d*·))) :=
    fun L law U ne inc => g L law U ne (Set.Subset.trans inc sub)
  have hf : x ∉ start := by simp [start];omega
  have ok := (scaled_extension d _ hd (by omega) hf).mp gg
  unfold allowed at ok
  omega

/-- A good set containing d, 4d, 24d cannot contain a multiple of 3d
    exceeding 528d. No restriction on intermediate terms is necessary. -/
theorem ceiling (S : Set ℕ) (g : Good S) (d : ℕ) (hd : 0<d)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S) (z : ℕ) (hz : z ∈ S)
    (div : d*3 ∣ z) : z ≤ d*528 := by
  obtain ⟨r,rfl⟩ := div
  rw [Nat.mul_assoc] at hz ⊢
  by_contra lt
  have large : 528 < 3*r := Nat.lt_of_mul_lt_mul_left (by omega : d*528 < d*(3*r))
  have := strongShape S g d hd h1 h4 h24 (3*r) hz large
  omega

/-- This forbids the three-number pattern anywhere within an infinite
    divisibility chain. We need no upper bound on its successive ratios. -/
theorem no_chain (S : Set ℕ) (g : Good S) (d : ℕ) (hd : 0<d)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S)
    (chain : ∀ x ∈ S, ∀ y ∈ S, x < y → x ∣ y) : ¬ S.Infinite := by
  have bound : S ⊆ ((Finset.range (d*528+1)) : Set ℕ) := by
    intro z hz
    have h : z ≤ d*528 := by
      by_cases lt : d*24 < z
      · have div : d*3 ∣ d*24 := ⟨8, by rw [Nat.mul_assoc]⟩
        exact ceiling S g d hd h1 h4 h24 z hz (dvd_trans div (chain _ h24 _ hz lt))
      have le := Nat.mul_le_mul_left d (show 24≤528 by decide)
      omega
    exact Finset.mem_range.mpr (by omega)
  exact fun hinf => hinf ((Finset.range (d*528+1)).finite_toSet.subset bound)

/-- Two starts of the pattern cannot be distinct if one divides the other. -/
theorem repeated (S : Set ℕ) (g : Good S) (d e : ℕ) (hd : 0<d) (he : 0<e)
    (h1 : d ∈ S) (h4 : d*4 ∈ S) (h24 : d*24 ∈ S)
    (j1 : e ∈ S) (j4 : e*4 ∈ S) (j24 : e*24 ∈ S) (div : d ∣ e) : e=d := by
  obtain ⟨r,rfl⟩ := div
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro z; simp [z] at he)
  have m : d*3 ∣ d*r*24 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (by omega : 3 ∣ r*24)
  have le := ceiling S g d hd h1 h4 h24 _ j24 m
  rw [Nat.mul_assoc] at le
  have upper : r*24 ≤ 528 := Nat.le_of_mul_le_mul_left le hd
  have test : ∀ x : ℕ, 0<x → d*x ∈ S → x ∈ start ∨ allowed x := by
    intro x px hx
    by_cases mem : x ∈ start
    · exact Or.inl mem
    have sub : members ((x::start).map (d*·)) ⊆ S := by
      intro y hy
      simp [members,start] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> assumption
    have gg : Good (members ((x::start).map (d*·))) :=
      fun L law U ne inc => g L law U ne (Set.Subset.trans inc sub)
    exact Or.inr ((scaled_extension d _ hd px mem).mp gg)
  rw [Nat.mul_assoc] at j4
  have A := test _ hp j1
  have B := test (r*4) (by omega) j4
  simp [start,allowed] at A B
  have : r=1 := by omega
  simp [this]

#print axioms repeated
#print axioms extension
#print axioms multiple
#print axioms goodScaled
#print axioms scaled_extension
#print axioms strongShape
#print axioms ceiling
#print axioms no_chain
end BCert.Ratio424
