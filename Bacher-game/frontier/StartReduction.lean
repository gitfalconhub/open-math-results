import Anchor
import DoublePeriod

/- Finite reduction for a second doubled pair. All game tests use the same
   BCert.Good predicate as the original all-subsets problem. -/
namespace BCert.LeastStart
open Strategy DoublePeriod

variable {p q x n : ℕ}

def checks (p x : ℕ) : List (List ℕ) :=
  [[x,p],[x,2*p],[x,2*p,p],[2*x,p],[2*x,2*p],[2*x,2*p,p]]

def stop (p x : ℕ) : Prop := ¬ (Allows p x ∧ Allows p (2*x))

def rejects (p x j : ℕ) (t : List ℕ) : Bool :=
  decide (0<p ∧ 0<x) && (checks p x).any (fun s =>
    (s.all fun a => decide (0<a)) && answer s j == some t)

/-- One legal move from a required pair or triple into a known P position
    certifies that the normalized start x fails. -/
theorem blocked (j : ℕ) {t : List ℕ} (safe : Loses t)
    (h : rejects p x j t = true) : stop p x := by
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hx⟩,s,hs,pos,E⟩ := h
  obtain ⟨L,law⟩ := exists_game
  rintro ⟨A,B⟩
  obtain ⟨P,Q,R⟩ := (allows_iff law hp hx).mp A
  obtain ⟨U,V,W⟩ := (allows_iff law hp (by omega : 0<2*x)).mp B
  have root : (↑s : Pos) ∈ L := by
    simp only [checks,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · exact P
    · exact Q
    · exact R
    · exact U
    · exact V
    · exact W
  unfold answer at E
  cases e : (children s)[j]? with
  | none => simp [e] at E
  | some w =>
    simp [e] at E
    have ok := safe L law
    rw [← E,canonical_ok] at ok
    exact (law _).mp root _ ((move_iff s pos ↑w).mpr ⟨w,List.mem_of_getElem? e,rfl⟩) ok

def Clear (p n : ℕ) : Prop := ∀ i<n, stop p (2*i+1)

theorem initial (p : ℕ) : Clear p 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem push (s : Clear p n) (h : stop p (2*n+1)) : Clear p (n+1) := by
  intro i hi
  by_cases eq : i=n
  · subst i;exact h
  exact s _ (by omega)

/-- Two odd doubled pairs require a simultaneous successful residue. -/
theorem necessity (op : p%2=1) (oq : q%2=1) (ne : p≠q)
    (G : Good (members [p,2*p,q,2*q])) :
    ∃ i<2*p, Allows p (2*i+1) ∧ Allows p (2*(2*i+1)) := by
  have hp : 0<p := by omega
  have A : Allows p q := by
    refine ⟨by simp; omega,?_⟩
    intro L law U hn hu
    apply G L law U hn
    intro x hx
    have H := hu hx
    simp [members] at H ⊢
    tauto
  have B : Allows p (2*q) := by
    refine ⟨by simp;omega,?_⟩
    intro L law U hn hu
    apply G L law U hn
    intro x hx
    have H := hu hx
    simp [members] at H ⊢
    tauto
  let z := q%(4*p)
  let k := q/(4*p)
  have lt : z<4*p := Nat.mod_lt _ (by omega)
  have e : z+4*p*k=q := Nat.mod_add_div q (4*p)
  have odd : z%2=1 := by
    rw [Nat.mul_assoc] at e
    omega
  have e' : 2*z+4*p*(2*k)=2*q := by
    calc
      _ = 2*(z+4*p*k) := by ring
      _ = _ := by rw [e]
  refine ⟨z/2,by omega,?_⟩
  rw [show 2*(z/2)+1=z by omega]
  rw [← shifts hp (show 0<z by omega) k, ← shifts hp (show 0<2*z by omega) (2*k),e,e']
  exact ⟨A,B⟩

#print axioms blocked
#print axioms necessity
end BCert.LeastStart
