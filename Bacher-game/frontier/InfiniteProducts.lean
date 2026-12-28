import Progression

/-!
A finite-products consequence of the simultaneous obstruction for
two additions to the seed 1,2 in Roland Bacher's subtraction game.
See progression.md for the game convention, the proof and earlier work.
-/

namespace BCert.Row12.Progression

private structure Products (N : ℕ) where
  vals : Finset ℕ
  one : 1 ∈ vals
  ok : ∀ x ∈ vals, 0<x ∧ x ≡ 1 [MOD N]

private def appendProducts {N : ℕ} (s : Products N) (t : ℕ)
    (pt : 0<t) (et : t ≡ 1 [MOD N]) : Products N where
  vals := s.vals ∪ s.vals.image (fun x => x*t)
  one := Finset.mem_union.mpr (Or.inl s.one)
  ok := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact s.ok _ h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨pp,ep⟩ := s.ok _ hp
    exact ⟨Nat.mul_pos pp pt,by simpa using ep.mul et⟩

/-- Choose a large multiplier with exactly the requested power of two,
    without changing the residue 1 modulo the odd parameter. -/
private theorem modifier {N : ℕ} (pn : 0<N) (on' : N%2=1) (e b : ℕ) :
    ∃ a, b < a ∧ a ≡ 1 [MOD N] ∧ ∃ v : ℕ, v%2=1 ∧ a=2^e*v := by
  obtain ⟨i,hi⟩ := Nat.odd_iff.mpr on'
  let c := 2*(i*(i+1))+1
  have pc : 0<c := by unfold c;omega
  have oc : c%2=1 := by unfold c;omega
  have eq : 2*c=N*N+1 := by rw [hi];unfold c;ring
  have ec : 2*c ≡ 1 [MOD N] := by rw [eq];exact Nat.ModEq.modulus_mul_add
  let w := 2*(N*(b+1))+1
  have ew : w ≡ 1 [MOD N] := by
    unfold w
    rw [Nat.mul_left_comm]
    exact Nat.ModEq.modulus_mul_add
  have ow : w%2=1 := by unfold w;omega
  have bw : b < w := by
    have := Nat.mul_le_mul_right (b+1) (show 1≤N from pn)
    unfold w
    omega
  have lo : w ≤ (2*c)^e*w := by
    simpa using Nat.mul_le_mul_right w (show 1 ≤ (2*c)^e from Nat.pow_pos (by omega))
  refine ⟨(2*c)^e*w,lt_of_lt_of_le bw lo,?_,c^e*w,?_,?_⟩
  · simpa using (ec.pow e).mul ew
  · rw [Nat.mul_mod,Nat.pow_mod,oc,one_pow,ow]
    decide
  rw [mul_pow,Nat.mul_assoc]

private def Eligible (L : Set Pos) (B N : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ d∈S, 0<d ∧ d ≡ 1 [MOD N]) →
    ∃ u M, 0<u ∧ 0<M ∧ M%2=1 ∧ u ≡ 1 [MOD 2*N] ∧ N∣M ∧
      ∀ d∈S, Reversed L (B*d*u) M

private def Chosen (L : Set Pos) (B N e b : ℕ) (s : Products N) (z : ℕ × ℕ) : Prop :=
  0<z.1 ∧ z.1 ≡ 1 [MOD N] ∧ b < z.1 ∧ s.vals.sup id < z.1 ∧
  (∃ v : ℕ, v%2=1 ∧ z.1=2^e*v) ∧ 0<z.2 ∧ z.2%2=1 ∧ N∣z.2 ∧
  ∀ p∈s.vals, Reversed L (B*(p*z.1)) z.2

private theorem choose_next {L : Set Pos} {B N : ℕ} (pn : 0<N) (on' : N%2=1)
    (available : Eligible L B N) (e b : ℕ) (s : Products N) :
    ∃ z : ℕ × ℕ, Chosen L B N e b s z := by
  obtain ⟨a,la,ea,v,ov,ev⟩ := modifier pn on' e (b+s.vals.sup id)
  let S := s.vals.image (fun p => p*a)
  have ad : ∀ d∈S, 0<d ∧ d ≡ 1 [MOD N] := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨pp,ep⟩ := s.ok p hp
    exact ⟨Nat.mul_pos pp (by omega),by simpa using ep.mul ea⟩
  obtain ⟨u,M,pu,pm,om,eu,nm,all⟩ := available S ad
  have ou : u%2=1 := eu.of_mul_right N
  have le : a ≤ a*u := by simpa using Nat.mul_le_mul_left a (show 1≤u from pu)
  refine ⟨(a*u,M),?_⟩
  unfold Chosen
  dsimp only
  refine ⟨by omega,?_,by omega,by omega,⟨v*u,?_,?_⟩,pm,om,nm,?_⟩
  · simpa using ea.mul (eu.of_mul_left 2)
  · rw [Nat.mul_mod,ov,ou]
  · rw [ev,Nat.mul_assoc]
  intro p hp
  rw [←Nat.mul_assoc p a,←Nat.mul_assoc B]
  exact all _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)

open Multiset

/-- The same modulus works for all nonempty finite products with a given
    last index. Both the lower bounds and the exact powers of two in the
    successive factors can be prescribed independently. -/
theorem finite_products {L : Set Pos} (law : IsPSet L) (h : ¬Family) :
    ∃ B N, 0<B ∧ 0<N ∧ N%2=1 ∧
      (∀ k : ℕ, 0<k → 8*(B*k)*(B*k+1) ::ₘ 4*(B*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L) ∧
      ∀ e b : ℕ → ℕ, ∃ f M : ℕ → ℕ, StrictMono f ∧
        (∀ i, b i < f i ∧ f i ≡ 1 [MOD N] ∧
          ∃ v : ℕ, v%2=1 ∧ f i=2^(e i)*v) ∧
        (∀ i, 0<M i ∧ M i%2=1 ∧ N∣M i) ∧
        ∀ (i : ℕ) (S : Finset ℕ), (∀ j ∈ S, j < i) →
          Reversed L (B*((∏ j ∈ S, f j)*f i)) (M i) := by
  classical
  obtain ⟨B,N,pb,pn,on',miss,all⟩ := simultaneous law h
  refine ⟨B,N,pb,pn,on',miss,?_⟩
  intro e b
  let z (i : ℕ) (s : Products N) :=
    Classical.choose (choose_next pn on' (show Eligible L B N from all) (e i) (b i) s)
  have spec (i : ℕ) (s : Products N) : Chosen L B N (e i) (b i) s (z i s) :=
    Classical.choose_spec (choose_next pn on' (show Eligible L B N from all) (e i) (b i) s)
  let seed : Products N := ⟨{1},by simp,by
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨by decide,Nat.ModEq.rfl⟩⟩
  let states : ℕ → Products N := Nat.rec (motive := fun _ => Products N) seed
    (fun i s => appendProducts s (z i s).1 (spec i s).1 (spec i s).2.1)
  let f (i : ℕ) := (z i (states i)).1
  let M (i : ℕ) := (z i (states i)).2
  have past (i : ℕ) (S : Finset ℕ) (less : ∀ j ∈ S, j < i) :
      (∏ j ∈ S, f j) ∈ (states i).vals := by
    induction i generalizing S with
    | zero =>
      have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun j hj => Nat.not_lt_zero j (less j hj))
      rw [hs,Finset.prod_empty]
      exact (states 0).one
    | succ i ih =>
      change (∏ j ∈ S, f j) ∈ (states i).vals ∪ (states i).vals.image (fun p => p*f i)
      apply Finset.mem_union.mpr
      by_cases hi : i ∈ S
      · right
        apply Finset.mem_image.mpr
        refine ⟨(∏ j ∈ S.erase i, f j),ih (S.erase i) ?_,Finset.prod_erase_mul _ _ hi⟩
        intro j hj
        obtain ⟨ne,s⟩ := Finset.mem_erase.mp hj
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (less j s)) ne
      left
      exact ih S (fun j hj => lt_of_le_of_ne (Nat.le_of_lt_succ (less j hj))
        (fun eq => hi (eq ▸ hj)))
  have step (i : ℕ) : Chosen L B N (e i) (b i) (states i) (f i,M i) := spec i (states i)
  refine ⟨f,M,?_,?_,?_,?_⟩
  · intro i j hij
    have old : f i ∈ (states j).vals := by
      simpa using past j {i} (by simpa using hij)
    exact lt_of_le_of_lt (Finset.le_sup (f:=id) old) (step j).2.2.2.1
  · intro i
    exact ⟨(step i).2.2.1,(step i).2.1,(step i).2.2.2.2.1⟩
  · intro i
    obtain ⟨_,_,_,_,_,a,b',c,_⟩ := step i
    exact ⟨a,b',c⟩
  intro i S less
  exact (step i).2.2.2.2.2.2.2.2 _ (past i S less)

#print axioms finite_products
end BCert.Row12.Progression
