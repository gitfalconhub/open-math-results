import RayGame

/- In a row W with no more odd hits past t, its even bits already alternate
   at shift d from just after t-a. Compare yuka30240's propagation criterion
   on the Left to Solve board for MathOverflow 401753, note 2764544. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple options)

variable {L : Set Pos} {a c d t r : ℕ}

theorem excludeA (law : IsPSet L) (pa : 0<a) (pr : 0<r)
    (yes : triple L a d r) : ¬triple L a d (r+a) := by
  intro hit
  have m : Move ((r+a) ::ₘ d ::ₘ a ::ₘ 0) (r ::ₘ d ::ₘ a ::ₘ 0) :=
    ⟨r+a,a,cons_le_cons _ (singleton_le.mpr (by simp)),pa,by omega,
      by rw [if_neg (show r+a≠a by omega),erase_cons_head,Nat.add_sub_cancel]⟩
  exact (law _).mp hit _ m yes

theorem excludeD (law : IsPSet L) (pd : 0<d) (pr : 0<r)
    (yes : triple L a d r) : ¬triple L a d (r+d) := by
  unfold triple at yes ⊢
  rw [cons_swap d a] at yes ⊢
  exact excludeA law pd pr yes

/-- A stopping point for the odd hits may include the initial segment
    through the smaller fixed heap. -/
def Stop (L : Set Pos) (a d t : ℕ) : Prop :=
  a≤t ∧ ∀ n>t, n%2=1 → ¬triple L a d n

theorem toggle (law : IsPSet L) (ha : a%2=1) (hd : d%2=0) (big : 2*a<d)
    (stop : Stop L a d t) (hr : t-a<r) (er : r%2=0) :
    triple L a d (r+d) ↔ ¬triple L a d r := by
  have pa : 0<a := by omega
  have lt : a<d := by omega
  have at0 := options law pa lt (show d<r+d by omega)
  have no : ¬triple L a (d-a) (r+d) := by
    intro u
    have hit : ¬triple L a d (r+d) := fun h => (at0.mp h).1 u
    apply stop.2 (r+d+a) (by omega) (by omega)
    rw [options law pa lt (by omega : d<r+d+a),Nat.add_sub_cancel]
    exact ⟨excludeA law pa (by omega) u,hit,stop.2 _ (by omega) (by omega)⟩
  rw [at0, and_iff_right no,and_iff_right (stop.2 (r+d-a) (by omega) (by omega)),
    Nat.add_sub_cancel]

/-- If an even row has no sufficiently high adjacent hits, the d-toggle
    forces strict alternation already throughout its whole valid range. -/
theorem rigid {W : ℕ → Prop} {s N : ℕ} (pd : 0<d) (ed : d%2=0)
    (alt : ∀ r>s, r%2=0 → (W (r+d) ↔ ¬W r))
    (no : ∀ r≥N, r%2=0 → W r → ¬W (r+2)) :
    d%4=2 ∧ (∀ r>s, r%2=0 → (W (r+2) ↔ ¬W r)) ∧
    (∀ r>s, ∀ q≥r, r%2=0 → q%4=r%4 → (W q ↔ W r)) := by
  have two (r : ℕ) (hr : s<r) (er : r%2=0) : W (r+d+d) ↔ W r := by
    rw [alt _ (by omega) (by omega),alt _ hr er,not_not]
  have ban (r : ℕ) (hr : s<r) (er : r%2=0) : W r → ¬W (r+2) := by
    induction h : N-r using Nat.strong_induction_on generalizing r with
    | h m ih =>
      by_cases le : N≤r
      · exact no r le er
      intro first second
      have u := (two r hr er).mpr first
      have v := (two (r+2) (by omega) (by omega)).mpr second
      rw [show r+2+d+d=r+d+d+2 by omega] at v
      exact ih (N-(r+d+d)) (by omega) (r+d+d) (by omega) (by omega) rfl u v
  have flip (r : ℕ) (hr : s<r) (er : r%2=0) : W (r+2) ↔ ¬W r := by
    refine ⟨fun v u => ban r hr er u v,?_⟩
    intro first
    by_contra second
    have u := (alt r hr er).mpr first
    have v := (alt (r+2) (by omega) (by omega)).mpr second
    rw [show r+2+d=r+d+2 by omega] at v
    exact ban _ (by omega) (by omega) u v
  have eq (r : ℕ) (hr : s<r) (q : ℕ) (le : r≤q) (er : r%2=0)
      (same : q%4=r%4) : W q ↔ W r := by
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (q-r)%4=0)
    have e : q=r+4*k := by omega
    rw [e]
    clear e hk same le
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r+4*(k+1)=r+4*k+2+2 by omega,
        flip _ (by omega) (by omega),flip _ (by omega) (by omega),not_not]
      exact ih
  refine ⟨?_,flip,eq⟩
  by_contra h
  have x := eq (2*s+2) (by omega) (2*s+2+d) (by omega) (by omega) (by omega)
  have y := alt (2*s+2) (by omega) (by omega)
  exact iff_not_self (x.symm.trans y)

#print axioms toggle
#print axioms rigid
end BCert.OddRow
