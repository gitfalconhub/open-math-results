import PairWindow
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
An arbitrary pattern of pair outcomes in a reduced arithmetic progression.
The two signs come from the elementary two-heap game. See the determinant
criterion discussed in Left to Solve PR 223090 and yuka30240's observation
on the residue minus one in board note 2764521.
-/

namespace PairWindow

variable {L : Set Pos} {u v d w a : ℕ}

private theorem signed_pair (law : IsPSet L) (hd : 0<d)
    (pu : u.Prime) (hu : 2<u) (pv : v.Prime) (lt : u<v)
    (e : Prop) [Decidable e] (h : v ≡ (if e then u-1 else 1) [MOD u]) :
    pair (d*u) (d*v) ∈ L ↔ e := by
  have cop := (Nat.coprime_primes pu pv).mpr lt.ne
  have g : primitive u v := by
    intro c cu cv
    have cd := Nat.dvd_gcd cu cv
    rw [cop.gcd_eq_one] at cd
    exact Nat.eq_one_of_dvd_one cd
  obtain ⟨x,y,hx,_,D,F⟩ := certificate law d hd u v pu.pos pv.pos g
  have ou := Nat.odd_iff.mp (pu.odd_of_ne_two (by omega))
  have ov := Nat.odd_iff.mp (pv.odd_of_ne_two (by omega))
  have X : x*v ≡ 1 [MOD u] := by
    rw [D,Nat.mul_comm y u]
    exact Nat.ModEq.modulus_mul_add
  have l : x<u := by
    by_contra z
    have z0 : x*v ≡ 0 [MOD u] := by
      rw [show x=u by omega]
      exact (dvd_mul_right _ _).modEq_zero_nat
    have := (z0.symm.trans X).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have W : pair (d*u) (d*v) ∈ L ↔ x%2=0 := by simpa [flag,ou,ov] using F
  rw [W]
  by_cases E : e
  · rw [if_pos E] at h
    have z : u ≡ 0 [MOD u] := (dvd_refl _).modEq_zero_nat
    have K : v+1 ≡ 0 [MOD u] := by
      have k := h.add_right 1
      rw [Nat.sub_add_cancel (by omega)] at k
      exact k.trans z
    have c : 1+x ≡ 0 [MOD u] := by
      have k := K.mul_left x
      rw [Nat.mul_add,mul_one,mul_zero] at k
      exact (X.symm.add_right _).trans k
    have M : x ≡ u-1 [MOD u] := by
      apply Nat.ModEq.add_left_cancel' 1
      rw [show 1+(u-1)=u by omega]
      exact c.trans z.symm
    have := M.eq_of_lt_of_lt l (by omega)
    exact iff_of_true (by omega) E
  · rw [if_neg E] at h
    have m := (h.mul_left x).symm.trans X
    rw [mul_one] at m
    have := m.eq_of_lt_of_lt l (by omega)
    exact iff_of_false (by omega) E

/-- Append simultaneous unit congruences at distinct prime moduli. -/
private theorem assemble_signed (hw : 0<w) (ca : a.Coprime w)
    (f t : ℕ → ℕ) (n : ℕ)
    (old : ∀ i<n, (f i).Prime ∧ w<f i ∧ ∀ j < i, f j<f i)
    (unit : ∀ i<n, (t i).Coprime (f i)) :
    ∃ m r : ℕ, 0<m ∧ r.Coprime m ∧
      (∀ q : ℕ, q.Prime → w<q → (∀ i<n, q≠f i) → q.Coprime m) ∧
      ∀ v : ℕ, v ≡ r [MOD m] → v ≡ a [MOD w] ∧ ∀ i<n, v ≡ t i [MOD f i] := by
  induction n with
  | zero =>
    refine ⟨w,a,hw,ca,fun q pq l _ => ?_,fun v V => ⟨V,by simp⟩⟩
    exact pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw l)
  | succ n ih =>
    obtain ⟨p,l,h⟩ := old n (by omega)
    obtain ⟨m,r,pm,rm,free,works⟩ := ih (fun i hi => old i (by omega)) (fun i hi => unit i (by omega))
    have fresh : (f n).Coprime m := free _ p l (fun i hi => (h i hi).ne')
    obtain ⟨x,X,Y⟩ := Nat.chineseRemainder fresh.symm r (t n)
    have xm : x.Coprime m := X.gcd_eq.trans rm.gcd_eq_one
    have xp : x.Coprime (f n) := Y.gcd_eq.trans (unit n (by omega)).gcd_eq_one
    refine ⟨m*f n,x,Nat.mul_pos pm p.pos,xm.mul_right xp,?_,?_⟩
    · intro q pq lq ne
      exact (free _ pq lq (fun i hi => ne i (by omega))).mul_right
        ((Nat.coprime_primes pq p).mpr (ne n (by omega)))
    · intro v V
      obtain ⟨vb,K⟩ := works v ((V.of_mul_right _).trans X)
      refine ⟨vb,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
      · exact K i lt
      exact (V.of_mul_left m).trans Y

/-- Any upper triangular array of prescribed outcomes can be imposed
on an increasing sequence of scaled primes in one reduced class.
The lower bound may vary arbitrarily with the vertex. -/
theorem prime_pair_graph (hw : 0<w) (ca : a.Coprime w)
    (E : ℕ → ℕ → Prop) (b : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, (f i).Prime ∧ 2<f i ∧ w<f i ∧ b i<f i ∧ f i ≡ a [MOD w]) ∧
      ∀ d : ℕ, 0<d → ∀ L : Set Pos, IsPSet L → ∀ i j : ℕ, i<j →
        (pair (d*f i) (d*f j) ∈ L ↔ E i j) := by
  classical
  let fits (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) (v : ℕ) : Prop :=
    v.Prime ∧ 2<v ∧ w<v ∧ b n<v ∧ v ≡ a [MOD w] ∧
      ∀ i : ℕ, ∀ h : i<n, g i h<v ∧ v ≡ (if E i n then g i h-1 else 1) [MOD g i h]
  let pick (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) := Classical.epsilon (fits n g)
  let f := Nat.strongRec (motive := fun _ => ℕ) pick
  have target (n : ℕ) : fits n (fun i _ => f i) (f n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq : f n = pick n (fun i _ => f i) := Nat.strongRec_eq pick n
      rw [eq]
      apply Classical.epsilon_spec
      let t := fun i => if E i n then f i-1 else 1
      have old (i : ℕ) (hi : i<n) : (f i).Prime ∧ w<f i ∧ ∀ j < i, f j<f i := by
        obtain ⟨p,_,l,_,_,H⟩ := ih i hi
        exact ⟨p,l,fun j hj => (H j hj).1⟩
      have unit (i : ℕ) (hi : i<n) : (t i).Coprime (f i) := by
        obtain ⟨p,l,_⟩ := ih i hi
        apply Nat.Coprime.symm
        apply p.coprime_iff_not_dvd.mpr
        apply Nat.not_dvd_of_pos_of_lt <;> unfold t <;> split <;> omega
      obtain ⟨m,r,pm,rm,_,W⟩ := assemble_signed hw ca f t n old unit
      obtain ⟨v,gt,pv,V⟩ := Nat.forall_exists_prime_gt_and_modEq
        (2+w+b n+(Finset.range n).sup f) pm.ne' rm
      obtain ⟨A,H⟩ := W v V
      refine ⟨v,pv,by omega,by omega,by omega,A,?_⟩
      intro i hi
      have hi' := Finset.le_sup (f:=f) (Finset.mem_range.mpr hi)
      exact ⟨show f i < v by omega,H i hi⟩
  refine ⟨f,fun i j ij => ((target j).2.2.2.2.2 i ij).1,?_,?_⟩
  · intro i
    obtain ⟨p,l,h,g,c,_⟩ := target i
    exact ⟨p,l,h,g,c⟩
  · intro d hd L law i j ij
    obtain ⟨lt,M⟩ := (target j).2.2.2.2.2 i ij
    exact signed_pair law hd (target i).1 (target i).2.1 (target j).1 lt (E i j) M

#print axioms prime_pair_graph

end PairWindow
