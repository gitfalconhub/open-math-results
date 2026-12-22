import OddFamily

/- A single aligned high triple is sufficient to prove the least full
   period, by PairWindow.aligned on both fixed heaps. -/
namespace BCert.OddFamily
open PairWindow (pair)
open OddRow (Bridge)
open EvenRay (triple)
variable {L : Set Pos} {a d k x J : ℕ}

private theorem every_multiple (law : IsPSet L) {q : ℕ}
    (pq : 0<q) (px : 0<x) (div : 2*q ∣ x) : pair x q ∈ L := by
  obtain ⟨r,hr⟩ := div
  have eq : x=(2*r)*q := by rw [hr];ring
  have pr : 0<2*r := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at eq;omega)
  rw [PairWindow.swap x q,eq]
  exact (PairWindow.scaled_pair law pq pr).mpr (by omega)

theorem aligned_row (oa : a%2=1) (hd : d=3*a+1) (cols : Bridge L a d J)
    (aligned : ∃ u>J, 2*d ∣ u ∧ triple L a d u)
    (hx : J<x) (dx : 2*d ∣ x) : triple L a d x := by
  have turn {y : ℕ} (hy : J<y) (ey : y%2=0) (i : ℕ) :
      triple L a d (y+2*d*i) ↔ triple L a d y := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ev : (y+2*d*i)%2=0 := (OddRow.parity_add (by omega : (2*d)%2=0) i).trans ey
      rw [Nat.mul_succ,show y+(2*d*i+2*d)=y+2*d*i+d+d by omega,
        cols.flip _ (by omega) (by omega),cols.flip _ (by omega) ev,not_not]
      exact ih
  obtain ⟨u,hu,du,hit⟩ := aligned
  have eu := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 2 d) du)
  have ex := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 2 d) dx)
  obtain ⟨i,hi⟩ := du
  obtain ⟨j,hj⟩ := dx
  have v := (turn hu eu j).mpr hit
  apply (turn hx ex i).mp
  rwa [←hi,Nat.add_comm,hj]

theorem multiples (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J)
    (aligned : ∃ u>J, 2*d ∣ u ∧ triple L a d u) :
    ∀ n>J, 2*a*d ∣ n → Good (members [k*n,k*d,k*a]) := by
  intro n hn div
  have da := dvd_trans (dvd_mul_right (2*a) d) div
  have dd : 2*d ∣ n := dvd_trans (show 2*d ∣ 2*a*d from ⟨a,by ring⟩) div
  exact (pass_iff law hk oa hd (by omega : d<n)).mpr
    ⟨every_multiple law (by omega) (by omega) dd,aligned_row oa hd cols aligned hn dd,
      every_multiple law (by omega) (by omega) da⟩

theorem iterate (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J) (high : J<x) (i : ℕ) :
    Pass k a d (x+2*a*d*i) ↔ Pass k a d x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,period law hk oa hd bound cols (by omega : J<x+2*a*d*i)]
    exact ih

theorem sharp (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J)
    (aligned : ∃ u>J, 2*d ∣ u ∧ triple L a d u) (p : ℕ) :
    (∃ N, ∀ n≥N, Good (members [k*(n+p),k*d,k*a]) ↔
      Good (members [k*n,k*d,k*a])) ↔ 2*a*d ∣ p := by
  constructor
  · rintro ⟨N,per⟩
    let y := 2*a*d*(J+N+1)
    have high : J<y ∧ N≤y := by
      have := Nat.le_mul_of_pos_left (J+N+1)
        (Nat.mul_pos (by omega : 0<2*a) (by omega : 0<d))
      unfold y
      omega
    have div : 2*a*d ∣ y := dvd_mul_right _ _
    have ok : Pass k a d y := multiples law hk oa hd bound cols aligned y high.1 div
    have roll (j : ℕ) : Pass k a d (y+p*j) := by
      induction j with
      | zero => simpa using ok
      | succ j ih =>
        rw [Nat.mul_succ,←Nat.add_assoc]
        exact (per _ (by omega)).mpr ih
    have all : ∀ r ∈ ({a,d} : Finset ℕ), 2*r ∣ p := by
      refine PairWindow.aligned law (S:={a,d}) (x:=y) (by simp;omega) (by omega) ?_ ?_
      · intro r hr
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with e|e <;> subst r
        · exact dvd_trans (dvd_mul_right _ _) div
        exact dvd_trans (show 2*d ∣ 2*a*d from ⟨a,by ring⟩) div
      · intro j r hr
        have w := (pass_iff law hk oa hd (by omega : d<y+p*j)).mp (roll j)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with e|e <;> subst r
        · exact w.2.2
        exact w.1
    obtain ⟨i,hi⟩ := all a (by simp)
    obtain ⟨j,hj⟩ := all d (by simp)
    have e : a*i=d*j := by
      rw [Nat.mul_assoc] at hi hj
      omega
    have q : d ∣ i := by
      have eq : i=d*i-3*(a*i) := by rw [hd,Nat.add_mul,Nat.mul_assoc,one_mul];omega
      rw [eq]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ⟨j,e⟩ _)
    obtain ⟨w,hw⟩ := q
    exact ⟨w,by rw [hi,hw];ring⟩
  · rintro ⟨i,rfl⟩
    exact ⟨J+1,fun _ hn => iterate law hk oa hd bound cols hn i⟩

#print axioms multiples
#print axioms sharp
end BCert.OddFamily
