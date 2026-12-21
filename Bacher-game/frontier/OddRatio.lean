import AllSeeds
import DiagonalCRT

/- Fixed 2-adic valuation, with no restriction at odd primes. -/
namespace PairWindow
variable {L : Set Pos} {S : Set ℕ} {r e k u h : ℕ}

def OddStart (S : Set ℕ) (k r u : ℕ) : Prop :=
  u%2=1 ∧ k*u ∈ S ∧ k*(r*u) ∈ S

private theorem diagonal_pairs (law : IsPSet L) (hk : 0<k)
    (caseR : (r=6 ∧ e=6) ∨ (r=12 ∧ e=8))
    (hu : 24<u) (U : u ≡ 1 [MOD 24]) (H : h ≡ 3 [MOD 8])
    (A : e*(3*h) ≡ 1 [MOD u]) :
    pair (k*u) (k*(3*h)) ∈ L ∧ pair (r*(k*u)) (r*(k*(3*h))) ∈ L ∧
    pair (k*u) (r*(k*(3*h))) ∈ L ∧ pair (k*(3*h)) (r*(k*u)) ∈ L := by
  have ur : u%24=1 := U
  have hh : h%8=3 := H
  have ou : u%2=1 := by omega
  have oh : h%2=1 := by omega
  have pr : 0<r := by omega
  have er : r%2=0 := by omega
  have he : e<u := by omega
  have pe := Nat.mul_pos (by omega : 0<e) (by omega : 0<3*h)
  obtain ⟨b,B⟩ := (Nat.modEq_iff_exists_eq_add (show 1≤e*(3*h) by omega)).mp A.symm
  have bh : b<h := by
    have lt := Nat.mul_lt_mul_of_pos_right (show e*3<u by omega) (show 0<h by omega)
    rw [Nat.mul_assoc,B] at lt
    exact Nat.lt_of_mul_lt_mul_left (by omega : u*b<u*h)
  have bp : 0<b := by
    by_contra z
    rw [show b=0 by omega,mul_zero] at B
    rcases caseR with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have bi : (h-b)*u ≡ 1 [MOD h] := by
    have E : e*(3*h)+(h-b)*u=1+h*u := by
      rw [B,Nat.add_assoc,Nat.mul_comm u b,← Nat.add_mul,Nat.add_sub_of_le bh.le]
    have C := congrArg (·%h) E
    rw [← Nat.mul_assoc, Nat.mul_comm (e*3), Nat.mul_add_mod_self_left,
        Nat.add_mul_mod_self_left] at C
    exact C
  have D : h-b ≡ r/3 [MOD 2*(r/3)] := by
    have Z := congrArg (·%8) B
    rw [Nat.mul_mod, Nat.mul_mod 3 h, hh, Nat.add_mod 1,
        Nat.mul_mod u b, show u%8=1 by omega] at Z
    change (h-b)%(2*(r/3))=(r/3)%(2*(r/3))
    rcases caseR with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at Z ⊢ <;> omega
  have test : if (3*h)%2=0 then e%2=1 else e%2=0 := by split <;> omega
  refine ⟨pass law hk (by omega) ou (by omega) he A test,?_,?_,?_⟩
  · rw [←Nat.mul_assoc, ←Nat.mul_assoc r k]
    exact pass law (Nat.mul_pos pr hk) (by omega) ou (by omega) he A test
  · rw [Nat.mul_left_comm r k]
    have Z : e+(r-e)*u ≡ r [MOD 2*r] := by
      have t := U.of_dvd (show 2*r∣24 by rcases caseR with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
      apply ((t.mul_left (r-e)).add_left e).trans
      rw [mul_one,Nat.add_sub_of_le (by omega : e≤r)]
    exact cross_scaled law hk (by omega) ou (by omega) pr er he A (by omega) Z
  · have D' : (h-b)+0*h ≡ r/3 [MOD 2*(r/3)] := by simpa using D
    have w := cross_scaled law (by omega : 0<k*3) (by omega : 1<h) oh
      (by omega : 0<u) (by omega : 0<r/3) (by omega) (by omega : h-b<h) bi (by omega) D'
    have E : (k*3)*(r/3*u) = r*(k*u) := by
      calc
        _ = (3*(r/3))*(k*u) := by ring
        _ = _ := by rw [show 3*(r/3)=r by omega]
    rwa [E,Nat.mul_assoc k 3] at w

private theorem diagonal_infinite (caseR : (r=6 ∧ e=6) ∨ (r=12 ∧ e=8)) :
    ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ (∀ L : Set Pos, IsPSet L → PairwiseP S L) ∧
      {u | OddStart S 1 r u}.Infinite := by
  have de : e∣24 := by rcases caseR with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨u,mono,large,res,chain⟩ := diagonal_crt de
  let f := fun i => 9^i*u i
  have pr : 0<r := by omega
  have pf (i : ℕ) : 0<f i := Nat.mul_pos (pow_pos (by decide) _) (lt_trans (by decide) (large i))
  have fm : StrictMono f := by
    intro i j lt
    have h : 9^i ≤ 9^j := Nat.pow_le_pow_right (by decide) lt.le
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mono lt) (by exact pow_pos (by decide : 0<9) i))
      (Nat.mul_le_mul_right (u j) h)
  have mod9 (n : ℕ) : 9^n ≡ 1 [MOD 8] := by
    simpa using (by decide : 9 ≡ 1 [MOD 8]).pow n
  have modU (i : ℕ) : u i ≡ 1 [MOD 8] := (res i).of_dvd (by decide)
  refine ⟨Set.range f ∪ Set.range (fun i => r*f i),?_,?_,?_⟩
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact pf i
    · exact Nat.mul_pos pr (pf i)
  · intro L law
    apply family_pairs law pr (by omega) pf
    intro i j lt
    obtain ⟨t,T⟩ : ∃ t, j-i=t+1 := ⟨j-i-1,by omega⟩
    let h := 3*(9^t*u j)
    have H : h ≡ 3 [MOD 8] := by
      simpa [h] using ((mod9 t).mul (modU j)).mul_left 3
    have E : 9^(j-i)*u j=3*h := by
      rw [T,pow_succ]
      unfold h
      ring
    have U := chain i j lt
    rw [E] at U
    have eq : f j = 9^i*(3*h) := by
      rw [←E,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lt.le]
    rw [eq]
    exact diagonal_pairs law (pow_pos (by decide) i) caseR (large i) (res i) H U
  · apply (Set.infinite_range_of_injective fm.injective).mono
    rintro _ ⟨i,rfl⟩
    have M : f i ≡ 1 [MOD 8] := by simpa [f] using (mod9 i).mul (modU i)
    refine ⟨(M.of_dvd (by decide : 2∣8)),?_,?_⟩
    · rw [one_mul]; exact Or.inl ⟨i,rfl⟩
    · rw [one_mul]; exact Or.inr ⟨i,rfl⟩

theorem odd_start_finite (law : IsPSet L) (good : PairwiseP S L)
    (hk : 0<k) (small : r=2 ∨ r=4) : {u | OddStart S k r u}.Finite := by
  apply (ratio_finite law good hk (show 0<r by omega) (by omega)
    (by rcases small with rfl|rfl <;> decide)).subset
  intro u h
  change OddStart S k r u at h
  have C := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h.1)
  refine ⟨?_,h.2⟩
  rcases small with rfl|rfl
  · exact C.mul_right C
  · exact C.mul_right (C.mul_right C)

/-- Infinite pairwise-P sets with infinitely many odd starts for multiplier r
    exist exactly for even r at least six. The same set works for any legal
    outcome predicate. This is a two-heap theorem, not a hereditary-P assertion. -/
theorem odd_start_iff (hr : 1<r) :
    (∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ (∀ L : Set Pos, IsPSet L → PairwiseP S L) ∧
      {u | OddStart S 1 r u}.Infinite) ↔ r%2=0 ∧ 6≤r := by
  constructor
  · rintro ⟨S,pos,P,I⟩
    obtain ⟨L,law⟩ := BCert.exists_game
    obtain ⟨u,hu⟩ := I.nonempty
    change OddStart S 1 r u at hu
    obtain ⟨_,x,y⟩ := hu
    rw [one_mul] at x y
    have p := pos u x
    have lt := Nat.mul_lt_mul_of_pos_right hr p
    rw [one_mul] at lt
    have er := (scaled_pair law p (by omega : 0<r)).mp (P L law u x (r*u) y lt.ne)
    refine ⟨er,?_⟩
    by_contra small
    exact I (odd_start_finite law (P L law) (by decide) (by omega))
  · rintro ⟨er,lb⟩
    by_cases small : r∣12
    · have H := Nat.le_of_dvd (by decide : 0<12) small
      have k : r=6 ∨ r=12 := by
        have test : ∀ i : Fin 13, 6≤i.val → i.val∣12 → i.val=6 ∨ i.val=12 := by decide
        exact test ⟨r,by omega⟩ lb small
      rcases k with rfl|rfl
      · exact diagonal_infinite (e:=6) (.inl ⟨rfl,rfl⟩)
      · exact diagonal_infinite (e:=8) (.inr ⟨rfl,rfl⟩)
    obtain ⟨a,c,h⟩ := unit_obstruction (by omega) small
    obtain ⟨S,pos,P,I⟩ := infinite_unit_class (by omega) er c h
    refine ⟨S,pos,P,I.mono ?_⟩
    intro u hu
    have co := Nat.Coprime.of_dvd_right (dvd_mul_right 2 r) hu.1.1
    exact ⟨Nat.odd_iff.mp (Nat.coprime_two_right.mp co),hu.1.2⟩

#print axioms odd_start_finite
#print axioms odd_start_iff
end PairWindow
