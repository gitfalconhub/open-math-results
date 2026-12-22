import Row12Even

/- A two-step descent rules out every late exception on an even column
   of an odd row. No finite search or computed bit table is required. -/
namespace BCert.Row12
variable {L : Set Pos} {i j m : ℕ}

set_option maxHeartbeats 3000000 in
theorem odd_step (R : Rules L) (hi : 2≤i) (od : i%2=1)
    (big : 2*i<m) (prev : ∀ t≥m, Phase L (i-1) t) (hj : m+4*i+1≤j) :
    Phase L i j := by
  classical
  have off (t : ℕ) (ht : m≤t) (odd : t%2=1) :
      ¬E L (i-1) t ∧ ¬D L (i-1) t ∧ ¬H L (i-1) t := by
    have h := prev t ht
    rwa [Phase,if_neg (by omega),if_pos odd] at h
  have link (t : ℕ) (ht : m≤t) (et : t%2=0) :
      (H L (i-1) t ↔ (t/(i-1))%2=1 ∧ ¬E L (i-1) t) ∧
      (D L (i-1) t ↔ ¬H L (i-1) t) := by
    have h := prev t ht
    rw [Phase,if_neg (by omega),if_neg (by omega)] at h
    exact h.2
  have banH (t : ℕ) (ht : m≤t) (et : t%2=0) : ¬H L i t := by
    intro h
    obtain ⟨_,a,b,_⟩ := (R.middle hi (by omega : 2*i<t)).mp h
    exact a ((link _ ht et).2.mpr b)
  have eOdd (t : ℕ) (ht : m+1≤t) (ot : t%2=1) :
      E L i t ↔ ¬E L i (t-1) ∧ ¬E L i (t-i) := by
    have a := (off _ (by omega) ot).1
    have b := banH (t-1) (by omega) (by omega)
    rw [R.left hi (by omega : 2*i<t)]
    simp only [a,b,not_false_eq_true,true_and,and_true]
  have hOdd (t : ℕ) (ht : m+1≤t) (ot : t%2=1) :
      H L i t ↔ (t/i)%2=1 ∧ ¬E L i t := by
    obtain ⟨_,a,b⟩ := off _ (by omega) ot
    have c := banH (t-1) (by omega) (by omega)
    rw [R.middle hi (by omega : 2*i<t)]
    simp only [a,b,c,not_false_eq_true,true_and]
  have par (t : ℕ) (ht : m+2≤t) (et : t%2=0) (y : E L i t) :
      ((t-1)/i)%2=0 := by
    obtain ⟨_,a,_,b⟩ := (R.left hi (by omega : 2*i<t)).mp y
    by_contra neq
    exact b ((hOdd (t-1) (by omega) (by omega)).mpr ⟨by omega,a⟩)
  have block (t : ℕ) (ht : m+i+3≤t) (et : t%2=0) (y : E L i t) :
      ¬E L i (t-1-i) := by
    intro c
    have a := flip (i:=i) (u:=t-1) (by omega) (by omega) (by omega)
      (par t (by omega) et y)
    have b := par (t-1-i) (by omega) (by omega) c
    rw [show t-1-1-i=t-1-i-1 by omega] at a
    omega
  have descend (t : ℕ) (ht : m+i+3≤t) (et : t%2=0) (y : E L i t) :
      E L i (t-2) := by
    have f := ((R.left hi (by omega : 2*i<t)).mp y).2.1
    by_contra h
    apply f
    apply (eOdd (t-1) (by omega) (by omega)).mpr
    exact ⟨by rwa [show t-1-1=t-2 by omega],block t ht et y⟩
  have noE (t : ℕ) (ht : m+2*i+2≤t) (et : t%2=0) : ¬E L i t := by
    intro y
    have series (k : ℕ) (le : 2*k≤i+1) : E L i (t-2*k) := by
      induction k with
      | zero => simpa using y
      | succ k ih =>
        rw [show t-2*(k+1)=t-2*k-2 by omega]
        exact descend (t-2*k) (by omega) (by omega) (ih (by omega))
    apply block t (by omega) et y
    rw [show t-1-i=t-2*((i+1)/2) by omega]
    exact series _ (by omega)
  have settledE (t : ℕ) (ht : m+3*i+2≤t) : E L i t ↔ t%2=1 := by
    by_cases odd : t%2=1
    · exact iff_of_true ((eOdd t (by omega) odd).mpr
        ⟨noE _ (by omega) (by omega),noE _ (by omega) (by omega)⟩) odd
    exact iff_of_false (noE _ (by omega) (by omega)) odd
  have noH (t : ℕ) (ht : m+3*i+2≤t) : ¬H L i t := by
    by_cases odd : t%2=1
    · exact fun h => ((hOdd t (by omega) odd).mp h).2 ((settledE t ht).mpr odd)
    exact banH _ (by omega) (by omega)
  have parD (t : ℕ) (ht : m≤t) (et : t%2=0) (d : D L i t) :
      (t/(i-1))%2=1 := by
    have a := ((R.right hi (by omega : 2*i<t)).mp d).1
    obtain ⟨b,c⟩ := link _ ht et
    exact (b.mp (by by_contra h;exact a (c.mpr h))).1
  have descendD (t : ℕ) (ht : m+3*i+3≤t) (et : t%2=0) (d : D L i t) :
      D L i (t-2) := by
    have f := ((R.right hi (by omega : 2*i<t)).mp d).2.1
    by_contra h
    apply f
    apply (R.right hi (by omega : 2*i<t-1)).mpr
    exact ⟨(off _ (by omega) (by omega)).2.1,by rwa [show t-1-1=t-2 by omega],
      noH _ (by omega)⟩
  have noD (t : ℕ) (ht : m+4*i≤t) (et : t%2=0) : ¬D L i t := by
    intro d
    have series (k : ℕ) (le : 2*k≤i-1) : D L i (t-2*k) := by
      induction k with
      | zero => simpa using d
      | succ k ih =>
        rw [show t-2*(k+1)=t-2*k-2 by omega]
        exact descendD (t-2*k) (by omega) (by omega) (ih (by omega))
    have a := parD t (by omega) et d
    have b := series ((i-1)/2) (by omega)
    rw [show t-2*((i-1)/2)=t-(i-1) by omega] at b
    have c := parD _ (by omega) (by omega) b
    rw [Nat.div_eq_sub_div (by omega : 0<i-1) (by omega : i-1≤t)] at a
    omega
  rw [Phase,if_pos od]
  refine ⟨settledE _ (by omega),?_,noH _ (by omega)⟩
  by_cases odd : j%2=1
  · exact iff_of_true ((R.right hi (by omega : 2*i<j)).mpr
      ⟨(off _ (by omega) odd).2.1,noD _ (by omega) (by omega),noH _ (by omega)⟩) odd
  exact iff_of_false (noD _ (by omega) (by omega)) odd

theorem phases (R : Rules L) (base : ∀ t, T 1≤t → Phase L 1 t)
    (hi : 0<i) (hj : T i≤j) : Phase L i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases small : i=1
    · subst i;exact base _ hj
    have hi' : 2≤i := by omega
    have pre : ∀ t≥T (i-1), Phase L (i-1) t :=
      fun _ ht => ih (i-1) (by omega) (by omega) ht
    rw [spacing hi'] at hj
    by_cases odd : i%2=1
    · rw [if_pos odd] at hj
      exact odd_step R hi' odd (high hi') pre (by omega)
    rw [if_neg odd] at hj
    exact even_step R hi' (by omega) (high hi') pre hj

end BCert.Row12
