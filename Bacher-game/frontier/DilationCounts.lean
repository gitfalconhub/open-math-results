import DilationCRT
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace BCert.Uniform
variable {B h Q d n r t : ℕ} {s : List ℕ}

/-- Successful normalized indices in the given residue class, over one full
    block of Q times the universal normalized period. -/
noncomputable def hits (s : List ℕ) (B h d r Q a t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico t (t+cycle B h*Q)).filter (fun n => n ≡ a [MOD Q] ∧ Test s d (d*n+r))

private theorem mem_hits {a : ℕ} :
    n ∈ hits s B h d r Q a t ↔
      (t ≤ n ∧ n < t+cycle B h*Q) ∧ n ≡ a [MOD Q] ∧ Test s d (d*n+r) := by
  classical
  simp only [hits,Finset.mem_filter,Finset.mem_Ico]

private theorem distinct_hits (s : List ℕ) (h d r a t : ℕ)
    (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p) :
    Set.InjOn (fun m : ℕ => m % cycle B h) (hits s B h d r Q a t : Set ℕ) := by
  intro x hx y hy e
  obtain ⟨⟨xl,xu⟩,xr,_⟩ := mem_hits.mp hx
  obtain ⟨⟨yl,yu⟩,yr,_⟩ := mem_hits.mp hy
  have eq : x ≡ y [MOD cycle B h*Q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime_cycle h large)).mp ⟨e,xr.trans yr.symm⟩
  rcases lt_trichotomy x y with lt|same|gt
  · have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp eq)
    omega
  · exact same
  · have z := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) ((Nat.modEq_iff_dvd' gt.le).mp eq.symm)
    omega

private theorem phases (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hq : 0<Q)
    (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p)
    (a b r : ℕ) (ht : start B h ≤ t) :
    b ∈ (hits s B h d r Q a t).image (fun m => m % cycle B h) ↔
      ∃ n, start B h ≤ n ∧ n % cycle B h = b ∧ Test s d (d*n+r) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨⟨lo,_⟩,_,ok⟩ := mem_hits.mp hn
    exact ⟨n, le_trans ht lo, rfl, ok⟩
  · rintro ⟨n,hn,rfl,ok⟩
    obtain ⟨m,lo,hi,eq,res,yes⟩ := prescribe_window hs height nd hd hn ok hq large a t ht
    exact ⟨m,mem_hits.mpr ⟨⟨lo,hi⟩,res,yes⟩,eq⟩

/-- The number of successful quotients in a class modulo Q is independent of
    the class, the start of the complete block and even the choice of allowed Q.
    For Q = 1 this is the unrestricted count on one normalized period. -/
theorem equal_counts {R u : ℕ}
    (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hq : 0<Q) (hr : 0<R)
    (largeQ : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p)
    (largeR : ∀ p : ℕ, p.Prime → p ∣ R → 2^B < p)
    (a b r : ℕ) (ht : start B h ≤ t) (hu : start B h ≤ u) :
    (hits s B h d r Q a t).card = (hits s B h d r R b u).card := by
  have E : (hits s B h d r Q a t).image (fun m => m % cycle B h) =
      (hits s B h d r R b u).image (fun m => m % cycle B h) := by
    ext i
    exact (phases hs height nd hd hq largeQ a i r ht).trans
      (phases hs height nd hd hr largeR b i r hu).symm
  rw [←Finset.card_image_of_injOn (distinct_hits s h d r a t largeQ),
      ←Finset.card_image_of_injOn (distinct_hits s h d r b u largeR),E]

#print axioms equal_counts
end BCert.Uniform
