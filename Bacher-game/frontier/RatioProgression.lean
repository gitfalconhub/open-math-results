import RatioInfinite

/- Combining pair conditions for several prescribed prime starts in Bacher's game.
   This part uses only the Chinese remainder theorem and the determinant criterion. -/
namespace PairWindow
variable {r u v b s : ℕ}

/-- The four pairs across two blocks must all be P. -/
def CrossPairs (r u v : ℕ) : Prop :=
  ∀ L : Set Pos, IsPSet L → pair u v ∈ L ∧ pair (r*u) (r*v) ∈ L ∧
    pair u (r*v) ∈ L ∧ pair v (r*u) ∈ L

theorem prime_unit (hr : 0<r) (p : u.Prime) (large : 2*r<u) :
    u.Coprime (2*r) :=
  p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) large)

private theorem small_inverse (hr : 0<r) (er : r%2=0) (cu : u.Coprime (2*r))
    (hs : s+2≤r) (es : s%2=0) :
    ∃ e : ℕ, 0<e ∧ e<2*r ∧ e%2=0 ∧ e+s*u ≡ r [MOD 2*r] := by
  obtain ⟨x,_,xe,_,X⟩ := fixed_inverse hr cu hs es er
  let e := x%(2*r)
  have E : e ≡ x [MOD 2*r] := Nat.mod_modEq x _
  have R := (E.add_right (s*u)).trans X
  have ee : e%2=0 := (show e%2=x%2 from E.of_mul_right r).trans xe
  refine ⟨e,?_,Nat.mod_lt _ (by omega),ee,R⟩
  by_contra h
  rw [show e=0 by omega,zero_add] at R
  have ou := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) cu))
  have M : r*u ≡ r [MOD 2*r] := by
    rw [Nat.mul_comm 2 r]
    simpa using (show u ≡ 1 [MOD 2] from ou).mul_left' r
  have H := Nat.ModEq.cancel_right_of_coprime cu.symm.gcd_eq_one (R.trans M.symm)
  have := H.eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem local_class (hr : 0<r) (er : r%2=0) (cb : b.Coprime (2*r))
    (p : u.Prime) (large : 2*r<u) (ok : ¬(u*b ≡ 1 [MOD 2*r])) :
    ∃ z : ℕ, z.Coprime u ∧
      ∀ v : ℕ, 2*r<v → v ≡ b [MOD 2*r] → v ≡ z [MOD u] → CrossPairs r u v := by
  have cu := prime_unit hr p large
  obtain ⟨s,t,hs,ht,es,_,C⟩ := lift_pair_parameters hr er cu cb ok
  obtain ⟨e,he,le,ee,E⟩ := small_inverse hr er cu hs es
  have ue : u.Coprime e := p.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt he (lt_trans le large))
  obtain ⟨z,Z⟩ := get_inverse ue.symm
  refine ⟨z,Nat.coprime_of_mul_modEq_one e (by rw [Nat.mul_comm z];exact Z),?_⟩
  intro v lv V h L law
  have cv : v.Coprime (2*r) := V.gcd_eq.trans cb.gcd_eq_one
  exact cross_lifts law hr er cu cv hs ht
    ((((V.mul_left u).mul_left _).add_left _).trans C) he ee E
    (lt_trans le large) (lt_trans le lv) ((h.mul_left e).trans Z)

private theorem assemble_class (hr : 0<r) (er : r%2=0) (cb : b.Coprime (2*r))
    (T : Finset ℕ)
    (ok : ∀ u ∈ T, u.Prime ∧ 2*r<u ∧ ¬(u*b ≡ 1 [MOD 2*r])) :
    ∃ m w : ℕ, 0<m ∧ w.Coprime m ∧ (∀ q : ℕ, q.Prime → 2*r<q → q∉T → q.Coprime m) ∧
      ∀ v : ℕ, 2*r<v → v ≡ w [MOD m] → v ≡ b [MOD 2*r] ∧ ∀ u ∈ T, CrossPairs r u v := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨2*r,b,by omega,cb,fun _ p l _ => prime_unit hr p l,?_⟩
    intro v _ h
    exact ⟨h,by simp⟩
  | @insert p T new ih =>
    obtain ⟨pu,lp,N⟩ := ok p (Finset.mem_insert_self _ _)
    obtain ⟨m,w,pm,wm,free,works⟩ := ih (fun q hq => ok q (Finset.mem_insert_of_mem hq))
    obtain ⟨z,zu,here⟩ := local_class hr er cb pu lp N
    obtain ⟨x,X,Y⟩ := Nat.chineseRemainder (free p pu lp new).symm w z
    have xm : x.Coprime m := X.gcd_eq.trans wm.gcd_eq_one
    have xp : x.Coprime p := Y.gcd_eq.trans zu.gcd_eq_one
    refine ⟨m*p,x,Nat.mul_pos pm pu.pos,xm.mul_right xp,?_,?_⟩
    · intro q pq lq fresh
      have ne : q≠p := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have f := free q pq lq (fun h => fresh (Finset.mem_insert_of_mem h))
      exact f.mul_right ((Nat.coprime_primes pq pu).mpr ne)
    · intro v lv V
      obtain ⟨vb,k⟩ := works v lv ((V.of_mul_right p).trans X)
      refine ⟨vb,?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|j
      · exact here v lv vb ((V.of_mul_left m).trans Y)
      exact k u j

/-- A whole reduced residue class simultaneously passes all pair tests between
    the new block and the old ones. The old starts need not work with one another. -/
theorem common_progression (hr : 0<r) (er : r%2=0) (cb : b.Coprime (2*r))
    (T : Finset ℕ) (ok : ∀ u ∈ T, u.Prime ∧ 2*r<u ∧ ¬(u*b ≡ 1 [MOD 2*r])) :
    ∃ m w : ℕ, 0<m ∧ w.Coprime m ∧
      ∀ v : ℕ, 2*r<v → v ≡ w [MOD m] → v ≡ b [MOD 2*r] ∧ ∀ u ∈ T, CrossPairs r u v := by
  obtain ⟨m,w,pm,c,_,P⟩ := assemble_class hr er cb T ok
  exact ⟨m,w,pm,c,P⟩

#print axioms common_progression
end PairWindow
