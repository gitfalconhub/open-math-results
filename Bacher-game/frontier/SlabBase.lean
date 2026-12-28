import Slab

/-! A symbolic entry at row 7. No finite game table or native evaluation. -/
namespace BCert.Row12.Sync
variable {L : Set Pos} {i t m b : ℕ}

theorem rowEven (p : Phase L i t) (ev : i%2=0) (et : t%2=0) :
    (E L i t ↔ ¬E L i (t-i)) ∧
    (H L i t ↔ (t/i)%2=1 ∧ ¬E L i t) ∧ (D L i t ↔ ¬H L i t) := by
  rwa [Phase,if_neg (by omega),if_neg (by omega)] at p

theorem rowOdd (p : Phase L i t) (ev : i%2=0) (ot : t%2=1) :
    ¬E L i t ∧ ¬D L i t ∧ ¬H L i t := by
  rwa [Phase,if_neg (by omega),if_pos ot] at p

theorem enabled (R : Rules L) (hm : 3 ≤ m) (om : m%2=1)
    (hb : 4 ≤ b) (eb : b%2=0) (q : (m*b/(m-1))%2=0)
    (prev : ∀ r ≥ m*(b-1), Phase L (m-1) r) :
    ∀ t ≥ m*b, Phase L m t :=
  fun _ hj => slab R hm om hb eb prev
    (startD R hm om hb eb (prev _ (Nat.mul_le_mul_left m (Nat.sub_le b 1))) q) hj

theorem row4 (law : IsPSet L) : ∀ t ≥ 13, Phase L 4 t := by
  have p3 : ∀ t ≥ 12, Phase L 3 t :=
    enabled (m:=3) (b:=4) (rules law) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ht => tail law (by decide : 0 < 2) (le_trans (by decide : T (3-1) ≤ 3*(4-1)) ht))
  exact fun _ ht => even_step (rules law) (by decide : 2 ≤ 4) (by decide)
    (by decide : 2*4 < 12) p3 ht

theorem phase5EH (law : IsPSet L) (ht : 20 ≤ t) :
    (E L 5 t ↔ t%2=1) ∧ (24 ≤ t → (D L 5 t ↔ t%2=1)) ∧ ¬H L 5 t := by
  have p := rowEven (row4 law 24 (by decide)) (by decide) (by decide)
  have d : D L 4 24 := p.2.2.mpr (fun h => (by decide : ¬(24/4:ℕ)%2=1) (p.2.1.mp h).1)
  have n : ¬D L 5 24 :=
    fun h => ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 24)).mp h).1 d
  exact fromAnchor (m:=5) (b:=4) (c:=24) (rules law) (by decide) (by decide)
    (by decide) (by decide) (fun _ hr => row4 law _ (by omega)) (by decide)
    (by decide) n ht

theorem row6 (law : IsPSet L) : ∀ t ≥ 25, Phase L 6 t := by
  have p5 : ∀ u ≥ 24, Phase L 5 u := by
    intro u hu
    have p := phase5EH law (t:=u) (by omega)
    rw [Phase,if_pos (by decide)]
    exact ⟨p.1,p.2.1 hu,p.2.2⟩
  exact fun _ ht => even_step (rules law) (by decide : 2 ≤ 6) (by decide)
    (by decide : 2*6 < 24) p5 ht

/-- The dangerous alternative on row 5 forces a mixed blocker on row 6. -/
theorem cross (law : IsPSet L) (d : D L 5 20) : H L 6 23 := by
  have p18 := rowEven (row4 law 18 (by decide)) (by decide) (by decide)
  have p22 := rowEven (row4 law 22 (by decide)) (by decide) (by decide)
  have o17 := rowOdd (row4 law 17 (by decide)) (by decide) (by decide)
  have o19 := rowOdd (row4 law 19 (by decide)) (by decide) (by decide)
  have d18 : D L 4 18 := p18.2.2.mpr (evenBan law (by decide) (by decide))
  have n18 : ¬D L 5 18 :=
    fun h => ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 18)).mp h).1 d18
  have h19 : H L 5 19 := by
    by_contra n
    exact ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 20)).mp d).2.1
      ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 19)).mpr ⟨o19.2.1,n18,n⟩)
  have noE : ¬E L 5 18 := by
    intro e
    have a := (stepE law (by decide : 2 ≤ 5) (by decide : 2*5 < 18)).mp e
    have m : ¬H L 5 16 := by
      have p := rowEven (row4 law 16 (by decide)) (by decide) (by decide)
      intro w
      have c := (stepH law (by decide : 2 ≤ 5) (by decide : 2*5 < 16)).mp w
      exact c.2.1 (p.2.2.mpr c.2.2.1)
    exact a.2.2.2 ((stepH law (by decide : 2 ≤ 5) (by decide : 2*5 < 17)).mpr
      ⟨by decide,o17.2.1,o17.2.2,m,a.2.1⟩)
  have noH : ¬H L 5 18 := by
    intro h
    exact ((stepH law (by decide : 2 ≤ 5) (by decide : 2*5 < 18)).mp h).2.1 d18
  have e14 : E L 5 14 := by
    by_contra n
    exact ((stepH law (by decide : 2 ≤ 5) (by decide : 2*5 < 19)).mp h19).2.2.2.2
      ((stepE law (by decide : 2 ≤ 5) (by decide : 2*5 < 19)).mpr ⟨o19.1,noE,n,noH⟩)
  have e18 : E L 4 18 :=
    p18.1.mpr ((stepE law (by decide : 2 ≤ 5) (by decide : 2*5 < 14)).mp e14).1
  have h22 : H L 4 22 := p22.2.1.mpr ⟨by decide,fun e => p22.1.mp e e18⟩
  have d22 : D L 5 22 := (stepD law (by decide) (by decide)).mpr
    ⟨fun y => p22.2.2.mp y h22,
      fun y => ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 21)).mp y).2.1 d,
      (phase5EH law (by decide : 20 ≤ 22)).2.2⟩
  have a23 := phase5EH law (by decide : 20 ≤ 23)
  exact (stepH law (by decide) (by decide)).mpr
    ⟨by decide,
     fun y => ((stepD law (by decide : 2 ≤ 5) (by decide : 2*5 < 23)).mp y).2.1 d22,
     a23.2.2,
     fun y => ((stepH law (by decide : 2 ≤ 6) (by decide : 2*6 < 22)).mp y).2.1 d22,
     fun y => ((stepE law (by decide : 2 ≤ 6) (by decide : 2*6 < 23)).mp y).1
       (a23.1.mpr (by decide))⟩

theorem start7 (law : IsPSet L) : ¬D L 7 42 := by
  intro d
  have p42 := rowEven (row6 law 42 (by decide)) (by decide) (by decide)
  have p36 := rowEven (row6 law 36 (by decide)) (by decide) (by decide)
  have p30 := rowEven (row6 law 30 (by decide)) (by decide) (by decide)
  have h42 : H L 6 42 := by
    by_contra n
    exact ((stepD law (by decide : 2 ≤ 7) (by decide : 2*7 < 42)).mp d).1 (p42.2.2.mpr n)
  have e36 : E L 6 36 := not_not.mp (fun n => (p42.2.1.mp h42).2 (p42.1.mpr n))
  have e24 : E L 6 24 := not_not.mp (fun n => p36.1.mp e36 (p30.1.mpr n))
  have a : ¬D L 5 20 :=
    fun h => ((stepE law (by decide : 2 ≤ 6) (by decide : 2*6 < 24)).mp e24).2.2.2
      (cross law h)
  have e5 : ∀ u ≥ 20, Phase L 5 u :=
    fun _ hu => slab (m:=5) (b:=4) (rules law) (by decide) (by decide) (by decide)
      (by decide) (fun _ ht => row4 law _ (by omega)) a hu
  have e6 : ∀ u ≥ 21, Phase L 6 u :=
    fun _ hu => even_step (rules law) (by decide : 2 ≤ 6) (by decide)
      (by decide : 2*6 < 20) e5 hu
  have v := enabled (m:=7) (b:=4) (rules law) (by decide) (by decide) (by decide)
    (by decide) (by decide) e6 42 (by decide)
  rw [Phase,if_pos (by decide)] at v
  exact (by decide : ¬(42:ℕ)%2=1) (v.2.1.mp d)

theorem row8 (law : IsPSet L) : ∀ t ≥ 43, Phase L 8 t := by
  have p7 : ∀ t ≥ 42, Phase L 7 t :=
    fun _ ht => slab (m:=7) (b:=6) (rules law) (by decide) (by decide) (by decide)
      (by decide) (fun _ h => row6 law _ (by omega)) (start7 law) ht
  exact fun _ ht => even_step (rules law) (by decide : 2 ≤ 8) (by decide)
    (by decide : 2*8 < 42) p7 ht

#print axioms cross
#print axioms start7
#print axioms row8
end BCert.Row12.Sync


/-!
For an odd row m, the same even quotient can be used on consecutive
pairs of rows as soon as twice that quotient is at least m+1.
This is the source of the factor-of-two gain in the quadratic term.
-/
namespace BCert.Row12.Sync
variable {L : Set Pos} {i m j : ℕ}

/-- Least even integer at least (m+1)/2. -/
def blocks (m : ℕ) := 2*((m+4)/4)

theorem aligned (om : m%2=1) : m+1 ≤ 2*blocks m ∧ 2*blocks m ≤ m+3 := by
  unfold blocks
  omega

theorem enough (hm : 9 ≤ m) : 2*(m+1) < m*blocks m := by
  have h := Nat.mul_le_mul_left m (show 4 ≤ blocks m by unfold blocks; omega)
  omega

theorem spacing (hm : 11 ≤ m) (om : m%2=1) :
    (m-2)*blocks (m-2)+1 ≤ m*(blocks m-1) := by
  have a := (aligned om).1
  have b : blocks (m-2) ≤ blocks m := by unfold blocks; omega
  have c := Nat.mul_le_mul_left (m-2) b
  rw [Nat.sub_mul m 2 (blocks m)] at c
  rw [Nat.mul_sub,Nat.mul_one]
  have d := Nat.mul_le_mul_right (blocks m) (show 2 ≤ m by omega)
  omega

theorem odd (law : IsPSet L) (hm : 9 ≤ m) (om : m%2=1)
    (hj : m*blocks m ≤ j) : Phase L m j := by
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    have hb : 4 ≤ blocks m := by unfold blocks; omega
    have eb : blocks m % 2 = 0 := by unfold blocks; omega
    have sm : blocks m < m-1 := by unfold blocks; omega
    refine enabled (rules law) (by omega) om hb eb (evenQuotient (by omega) eb sm)
      ?_ j hj
    intro t ht
    by_cases first : m=9
    · subst m
      exact row8 law _ (le_trans (by decide : 43 ≤ 9*(blocks 9-1)) ht)
    have old : ∀ z ≥ (m-2)*blocks (m-2), Phase L (m-2) z :=
      fun _ hz => ih (m-2) (by omega) (by omega) (by omega) hz
    have gap := spacing (by omega : 11 ≤ m) om
    have sz := enough (by omega : 9 ≤ m-2)
    exact even_step (rules law) (by omega : 2 ≤ m-1) (by omega)
      (by omega : 2*(m-1) < (m-2)*blocks (m-2)) old (by omega)

theorem even (law : IsPSet L) (hi : 10 ≤ i) (ev : i%2=0)
    (hj : (i-1)*blocks (i-1)+1 ≤ j) : Phase L i j := by
  have h := enough (by omega : 9 ≤ i-1)
  exact even_step (rules law) (by omega) ev
    (by omega : 2*i < (i-1)*blocks (i-1))
    (fun _ ht => odd law (by omega : 9 ≤ i-1) (by omega) ht) hj

/-- Sufficient column. The four small odd/even pairs are separated
    from the uniform formula, so it applies to every positive row. -/
def onset (i : ℕ) : ℕ :=
  if i ≤ 2 then T i else
  if i ≤ 4 then i+9 else
  if i ≤ 6 then i+19 else
  if i ≤ 8 then i+35 else
  if i%2=1 then i*blocks i else (i-1)*blocks (i-1)+1

theorem settled (law : IsPSet L) (hi : 0 < i) (hj : onset i ≤ j) : Phase L i j := by
  unfold onset at hj
  split at hj
  · exact tail law hi hj
  split at hj
  · by_cases e : i=3
    · subst i
      exact enabled (m:=3) (b:=4) (rules law) (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun _ hr => tail law (by decide : 0 < 2) (le_trans (by decide : T (3-1) ≤ 3*(4-1)) hr)) _ hj
    have eq : i=4 := by omega
    subst i
    exact row4 law _ hj
  split at hj
  · by_cases e : i=5
    · subst i
      have p := phase5EH law (t:=j) (by omega)
      rw [Phase,if_pos (by decide)]
      exact ⟨p.1,p.2.1 hj,p.2.2⟩
    have eq : i=6 := by omega
    subst i
    exact row6 law _ hj
  split at hj
  · by_cases e : i=7
    · subst i
      exact slab (m:=7) (b:=6) (rules law) (by decide) (by decide) (by decide)
        (by decide) (fun _ h => row6 law _ (by omega)) (start7 law) hj
    have eq : i=8 := by omega
    subst i
    exact row8 law _ hj
  split at hj
  · exact odd law (by omega) (by omega) hj
  exact even law (by omega) (by omega) hj

theorem size (hi : 9 ≤ i) : 2*onset i ≤ i^2+3*i := by
  unfold onset
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases om : i%2=1
  · rw [if_pos om]
    have q := Nat.mul_le_mul_left i (aligned om).2
    rw [← Nat.mul_assoc, Nat.mul_comm i 2,Nat.mul_assoc,Nat.mul_add,Nat.mul_comm i 3] at q
    simpa [sq] using q
  rw [if_neg om]
  have q := Nat.mul_le_mul_left (i-1) (aligned (by omega : (i-1)%2=1)).2
  have p : i-1+3=i+2 := by omega
  rw [p,← Nat.mul_assoc,Nat.mul_comm (i-1) 2,Nat.mul_assoc,Nat.mul_add,Nat.sub_mul i 1 i,
      Nat.one_mul,Nat.mul_comm (i-1) 2] at q
  rw [sq]
  omega

#print axioms odd
#print axioms even
#print axioms settled
#print axioms size
end BCert.Row12.Sync

namespace BCert.Row12.Sync
variable {L : Set Pos} {i j b : ℕ}

theorem ltOnset (hi : 0 < i) (hj : onset i ≤ j) : i < j := by
  unfold onset at hj
  split at hj
  · have := large hi hj
    omega
  split at hj
  · omega
  split at hj
  · omega
  split at hj
  · omega
  split at hj
  · have := enough (by omega : 9 ≤ i)
    omega
  have := enough (by omega : 9 ≤ i-1)
  omega

/- The two period deductions adapt the existing Row12Period proof.
   Only the onset and its justification have changed. -/
theorem shifts (law : IsPSet L) (hi : 0 < i) (hj : onset i≤j) :
    (E L i (j+2*i) ↔ E L i j) ∧ (H L i (j+2*i) ↔ H L i j) ∧
    (D L i (j+2*i) ↔ D L i j) := by
  classical
  have first := settled law hi hj
  have last := settled law hi (by omega : onset i≤j+2*i)
  by_cases oi : i%2=1
  · rw [Phase,if_pos oi] at first last
    rw [first.1,last.1,first.2.1,last.2.1]
    exact ⟨by omega,iff_of_false last.2.2 first.2.2,by omega⟩
  rw [Phase,if_neg oi] at first last
  by_cases oj : j%2=1
  · rw [if_pos oj] at first
    rw [if_pos (by omega)] at last
    exact ⟨iff_of_false last.1 first.1,iff_of_false last.2.2 first.2.2,
      iff_of_false last.2.1 first.2.1⟩
  have mid := settled law hi (by omega : onset i≤j+i)
  rw [Phase,if_neg oi,if_neg (by omega)] at mid
  rw [if_neg oj] at first
  rw [if_neg (by omega)] at last
  have e : E L i (j+2*i) ↔ E L i j := by
    rw [last.1,show j+2*i-i=j+i by omega,mid.1,show j+i-i=j by omega,not_not]
  have div : (j+2*i)/i=j/i+2 := by
    rw [Nat.div_eq_sub_div hi (by omega : i≤j+2*i),show j+2*i-i=j+i by omega,
      Nat.div_eq_sub_div hi (by omega : i≤j+i),show j+i-i=j by omega]
  have h : H L i (j+2*i) ↔ H L i j := by
    rw [last.2.1,first.2.1,e,div,show (j/i+2)%2=(j/i)%2 by omega]
  exact ⟨e,h,by rw [last.2.2,first.2.2,h]⟩

/-- The four-pile positions with first entries 1 and 2 and any third
    entry at least 2 repeat after 4i once the last entry reaches 2onset(i).
    The two rows 2i and 2i+1 share a period and a sufficient threshold. -/
theorem period (law : IsPSet L) (hi : 0 < i) (hb : 2*onset i≤b) :
    (P L (2*i) (b+4*i) ↔ P L (2*i) b) ∧
    (P L (2*i+1) (b+4*i) ↔ P L (2*i+1) b) := by
  let j := b/2
  have hj : onset i≤j := by dsimp [j];omega
  have hj' := ltOnset hi hj
  obtain ⟨e,h,d⟩ := shifts law hi hj
  rcases (show b=2*j ∨ b=2*j+1 by dsimp [j];omega) with be|bo
  · rw [be,show 2*j+4*i=2*(j+2*i) by omega]
    exact ⟨e,iff_of_false (mixedBan law hi (by omega : i < j+2*i))
      (mixedBan law hi (by omega : i < j))⟩
  rw [bo,show 2*j+1+4*i=2*(j+2*i)+1 by omega]
  exact ⟨h,d⟩


#print axioms period
end BCert.Row12.Sync
