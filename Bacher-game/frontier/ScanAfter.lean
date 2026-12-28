import IntervalModel
import StripBudget

/-!
The budgeted predecessor scan cannot contradict any independent
completion of the earlier word when the completion is propagated
by the interval rule. This proves dominance over scanning only
the final bits at the same width.
-/
namespace BCert.Second.Trace
open BCert.Window
open Classical
noncomputable section

variable {p : Field} {i j w x n r T : Nat} {f g left : Prop}
  {c : Nat → Nat} {z : Word}

theorem fit_lower {v : Nat} (ok : Fits (scan p i w j) f) (le : v≤w) :
    Fits (scan p i v j) f := by
  have h := increase (p:=p) (i:=i) (j:=j) le
  exact ⟨fun u => ok.1 (h.1 u), fun u => ok.2 (h.2 u)⟩

theorem fits_gate {u v : Prop} (hi : 0<i) (hj : 2*i+1≤j)
    (zero : reset p i j → ¬g)
    (west : ¬reset p i j → Fits (scan p i w (prev p i j)) u)
    (lag : Fits (scan p i w (j-i)) v)
    (rule : ¬reset p i j → (g ↔ ¬u ∧ ¬v)) :
    Fits (scan p i w j) g := by
  rw [scan,dif_pos ⟨hj,hi⟩]
  split
  · rename_i yes
    exact ⟨fun _ => zero yes,False.elim⟩
  rename_i no
  rw [shift]
  exact blend_sound (fun _ => fit_lower (west no) (Nat.sub_le _ _)) lag (rule no)

theorem synthetic_mid (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (ok : clear p i x) (old : Fits (scan p i w (x-i)) f) :
    Fits (scan p i w x) (¬f) := by
  have b : i+2 < prev p i x := by unfold prev; split <;> omega
  have dead := stop l (by omega) b ok.2
  exact fits_gate (by omega) (by omega) (fun v => (ok.1 v).elim)
    (fun _ => scan_sound l d (by omega) _ _) old
    (fun _ => (and_iff_right dead).symm)

theorem synthetic_west (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (c : ((x+i-2)/i)%2=0) (ok : clear p i x)
    (before : ¬p.E (i-1) (x+i-1) → Fits (scan p i w (x+i-2)) left) :
    Fits (scan p i w (x+i-1)) (¬p.E (i-1) (x+i-1) ∧ ¬left) := by
  have j2 : x+i-1-1=x+i-2 := by omega
  have low : ¬openH p i (x+i-1-1) := by rw [j2];simp [openH,c]
  have off := empty_west l d hi hx ok
  apply fits_gate (u:=left) (v:=p.E i (x-1)) (by omega) (by omega)
  · exact fun u h => low (u.resolve_left h.1).1
  · intro no
    rw [prev,if_neg low,j2]
    exact before (fun b => no (.inl b))
  · rw [show x+i-1-i=x-1 by omega]
    exact scan_sound l d (by omega) _ _
  intro no
  have free : ¬p.E (i-1) (x+i-1) := fun b => no (.inl b)
  simp [free,off]

theorem synthetic_step (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0)
    (no : ¬p.E (i-1) (x+i)) (ok : clear p i x)
    (old : Fits (scan p i w (x-i)) f)
    (before : ¬p.E (i-1) (x+i-1) → Fits (scan p i w (x+i-2)) left) :
    Fits (scan p i w (x+i)) (f ∧ (¬p.E (i-1) (x+i-1) → left)) := by
  have inactive : ¬openH p i (x+i-1) := by simp [openH,b]
  apply fits_gate (u:=¬p.E (i-1) (x+i-1) ∧ ¬left) (v:=¬f) (by omega) (by omega)
  · exact fun q => (inactive (q.resolve_left no).1).elim
  · intro _
    rw [prev,if_neg inactive]
    exact synthetic_west l d hi hx c ok before
  · rw [Nat.add_sub_cancel]
    exact synthetic_mid l d hi hx ok old
  intro _
  by_cases yes : p.E (i-1) (x+i-1) <;> simp [yes,and_comm]

#print axioms fit_lower
#print axioms fits_gate
#print axioms synthetic_mid
#print axioms synthetic_west
#print axioms synthetic_step
end
end BCert.Second.Trace
