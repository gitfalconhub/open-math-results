import ExtraEdges

/-!
Use the complete common progression witness from LeftSixLine.
The reduced class and prime argument follow LeftSixTwin.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Progression Window BCert.Counterflow.FixedPair
variable {L : Set Pos} {k a N m : ℕ}

structure Aligned (L : Set Pos) (k N : ℕ) : Prop where
  tracks : Tracks L k N
  center : ∃ x, k=60*x+59 ∧ Center L x N

theorem Aligned.residue (h : Aligned L k N) : k%360=359 := by
  obtain ⟨x,eq,cx⟩ := h.center
  have := cx.six
  omega

theorem Aligned.twin (h : Aligned L k N) (law : IsPSet L) : Twin L k N := by
  refine ⟨h.tracks,h.residue,fun s fit md => ?_⟩
  obtain ⟨x,shape,cx⟩ := h.center
  subst k
  have ready := cx.profile law fit md
  exact ⟨Counterflow.WestPair.game law h.tracks (by omega) fit (by omega) ready
    (cx.west law fit md),ordinary law h.tracks (by omega) fit (by omega) ready⟩

theorem Aligned.block (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=45) : Block L k a := by
  obtain ⟨x,shape,cx⟩ := h.center
  have start := anchor47 law h.tracks cx shape (by omega : (a+2)%120=47) (by omega)
  have west := bonus75 law h.tracks cx shape (by omega : (a+30)%120=75) (by omega)
  have east := bonus115 law h.tracks cx shape (by omega : (a+70)%120=115) (by omega)
  have tail := (h.twin law).passage (by omega : a+110≤N) (by omega)
  rw [show a+2-2=a by omega] at start
  rw [show a+30-6=a+24 by omega] at west
  rw [show a+70-6=a+64 by omega] at east
  rw [show a+110-6=a+104 by omega,show a+110-2=a+108 by omega] at tail
  exact ⟨start,west,east,tail.1,tail.2.1⟩

theorem alignedProgression (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ b M c : ℕ, 0 < M ∧ b.Coprime M ∧
      ∀ k, c < k → k ≡ b [MOD M] → Aligned L k N := by
  obtain ⟨s,ready⟩ := allRows law none N
  have odd : (2*s.a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨2*s.a+1,2*s.m,2*s.a+1+2*s.cut,Nat.mul_pos (by decide) s.pos,
    Nat.Coprime.mul_right odd s.right,?_⟩
  intro k gt eq
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*s.a+1 ≤ k)).mp eq.symm
  have shape : k=2*(s.a+s.m*j)+1 := by rw [hj];ring
  have mem : s.has (s.a+s.m*j) :=
    ⟨by omega,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  obtain ⟨tr,x,hx,cx⟩ := ready _ mem
  exact ⟨by rw [shape];exact tr, x,by omega, cx⟩

theorem alignedPrimes (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, Aligned L (p^(d*j+1)) N := by
  obtain ⟨b,M,c,pos,unit,h⟩ := alignedProgression law none N
  refine ⟨M.totient,Nat.totient_pos.mpr pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (c+u) pos.ne' unit
  have up : p.Coprime M := eq.gcd_eq.trans unit
  refine ⟨p,by omega,hp,(h p (by omega) eq).residue,fun j => ?_⟩
  have pp : p≤p^(M.totient*j+1) := Nat.le_self_pow (by omega) _
  have e := ((Nat.ModEq.pow_totient up).pow j).mul_right p
  rw [← pow_mul,one_pow,one_mul,← pow_succ] at e
  exact h _ (by omega) (e.trans eq)


theorem Aligned.count (p : Aligned L k N) (law : IsPSet L) (fit : 45+120*m≤N) :
    34*m ≤ total (kept L k) 45 (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have prev := ih (by omega)
    have fit' : 45+120*m+120≤N := by omega
    have mod' : (45+120*m)%120=45 := by omega
    have chunk := (p.block law fit' mod').count p.tracks law fit' mod'
    rw [Nat.mul_succ,Nat.mul_succ,splitCost (by omega : 120*m≤120*m+120),
      Nat.add_sub_cancel_left]
    exact Nat.add_le_add prev chunk

theorem seventeenSixtieths (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        45+120*m < k ∧ 34*m ≤ total (kept L k) 45 (120*m) ∧
          ∀ t, k/3-1≤t → 34*m ≤ changes (Travel.sample L k t) 45 (120*m) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (45+120*m)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := all j
  have held := h.count law (m:=m) le_rfl
  exact ⟨by have := h.tracks.high;omega,held,fun t ht => le_trans held (kept_le _ _ _ _ ht)⟩

theorem family_of_small (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u<p → p.Prime → p%360=359 →
      changes (Travel.sample L p (p/3-1)) 45 (120*m) < 34*m) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := seventeenSixtieths law none m
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  have h := (all 0).2.2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (h _ le_rfl)) (cap p gt hp mod)


#print axioms Aligned.block
#print axioms alignedProgression
#print axioms alignedPrimes
#print axioms Aligned.count
#print axioms seventeenSixtieths
#print axioms family_of_small
end BCert.Row12.Neighbors.Six.Extra
