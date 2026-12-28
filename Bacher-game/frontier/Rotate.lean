import ThirdSet
import PairRecovery

/- The index-three obstruction in ThirdAnchor and Ho2ru's progression
   lemma in LiftIndex can be tested after tripling an entire position.
   This keeps the same witness at every common scale, even if three
   divides that scale but neither original pile. -/
namespace BCert.Single
open PairWindow
variable {L : Set Pos} {a d p R t x z : ℕ}

theorem rotate_at_scale (law : IsPSet L) (pd : 0 < d) (pa : 0 < a)
    (px : 0 < x) (pz : 0 < z) (da : a ∣ R) (pr : 0 < R)
    (bound : 2*(d*R) ∣ 3*p)
    (hits : ∀ i : ℕ, pair (d*a) (d*z+p*i) ∈ L)
    (same : z ≡ x [MOD 2*R])
    (bad : pair (3*a) (3*x+t*(2*R)) ∉ L) :
    2*(d*R) ∣ p := by
  by_contra miss
  have pp : 0 < p := Nat.pos_of_ne_zero (fun h => miss (by rw [h];simp))
  obtain ⟨w,pw,eq,idx⟩ := Fibers.index_three (Nat.mul_pos pd pr) bound miss
  have gcd : Nat.gcd p (2*(d*a)) ∣ 2*w := by
    rw [←idx]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left d da)))
  have dv : 2*w ∣ d*(2*R) := by
    rw [Nat.mul_left_comm d 2,eq,←Nat.mul_assoc]
    exact dvd_mul_right _ _
  have sh : d*x+t*(2*w) ≡ d*x [MOD 2*w] := by
    simp
  have rel := sh.trans ((same.symm.mul_left' d).of_dvd dv)
  have all : ∀ i : ℕ, pair (d*a) (d*z+p*i) ∈ L ↔ True :=
    fun i => iff_true_intro (hits i)
  have py : 0 < d*x+t*(2*w) := Nat.add_pos_left (Nat.mul_pos pd px) _
  have hit := (Fibers.transfer law (Nat.mul_pos pd pa) (Nat.mul_pos pd pz)
    pp all _ py (rel.of_dvd gcd)).mpr trivial
  have big : pair (3*(d*a)) (3*(d*x+t*(2*w))) ∈ L :=
    (BacherScaling.scale_iff (by decide : 0 < 3) law (pair (d*a) (d*x+t*(2*w)))).mpr hit
  have e : 3*(d*x+t*(2*w)) = d*(3*x+t*(2*R)) := by
    calc
      _ = 3*(d*x)+t*(2*(w*3)) := by ring
      _ = d*(3*x+t*(2*R)) := by rw [←eq];ring
  rw [Nat.mul_left_comm 3 d a,e] at big
  exact bad ((BacherScaling.scale_iff pd law (pair (3*a) (3*x+t*(2*R)))).mp big)

/-- A single forbidden rotation after tripling forces the full period
    divisor for every common scaling. The period in this statement is
    for *all* positive additions to the scaled starter. -/
theorem scale_period_of_rotation {s : List ℕ}
    (law : IsPSet L) (pd : 0 < d) (nd : s.Nodup)
    (positive : ∀ b ∈ s, 0 < b) (mem : a ∈ s)
    (pr : 0 < R) (upper : ∀ b ∈ s, b ∣ R)
    (least : ∀ q : ℕ, (∀ b ∈ s, b ∣ q) → R ∣ q)
    (px : 0 < x)
    (many : ∀ M : ℕ, ∃ z > M, Extends s z ∧ z ≡ x [MOD 2*R])
    (bad : pair (3*a) (3*x+t*(2*R)) ∉ L)
    (step : ∃ M : ℕ, ∀ y ≥ M,
      Extends (s.map (d * ·)) (y+p) ↔ Extends (s.map (d * ·)) y) :
    2*(d*R) ∣ p := by
  obtain ⟨M,per⟩ := step
  obtain ⟨u,gt,hit,e⟩ := many M
  have scaled_hit := LocalWindow.scaled pd nd hit
  have late : M ≤ d*u := le_trans gt.le (Nat.le_mul_of_pos_left u pd)
  have line (b : ℕ) (hb : b ∈ s) : ∀ i : ℕ, pair (d*b) (d*u+p*i) ∈ L :=
    pair_hits law (List.mem_map.mpr ⟨b,hb,rfl⟩) scaled_hit per late
  have bound (b : ℕ) (hb : b ∈ s) : 2*d*b ∣ 3*p := by
    rw [Nat.mul_assoc]
    exact Fibers.progression (Z := True) law (Nat.mul_pos pd (positive _ hb)) scaled_hit.1
      (fun i => iff_true_intro (line b hb i))
  have div : 2*d ∣ 3*p := dvd_trans (dvd_mul_right _ _) (bound a mem)
  obtain ⟨q,eq⟩ := div
  have full : 2*(d*R) ∣ 3*p := by
    rw [eq,←Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    apply least
    intro b hb
    have h := bound b hb
    rw [eq] at h
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2*d)).mp h
  exact rotate_at_scale law pd (positive a mem) px hit.1 (upper a mem) pr full
    (line a mem) e bad

#print axioms rotate_at_scale
#print axioms scale_period_of_rotation
end BCert.Single
