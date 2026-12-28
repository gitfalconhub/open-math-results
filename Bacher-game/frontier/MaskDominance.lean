import ScanAfter

namespace BCert.Second.Trace
open BCert.Window
open Classical
noncomputable section

variable {p : Field} {i w n r T a h : Nat} {c : Nat → Nat} {z : Word}

def certAt (p : Field) (i w : Nat) (c : Nat → Nat) (z : Word) (t s : Nat) :=
  Fits (scan p i w (atX i (2*t) s)) (model p i c z t s)

theorem forward (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (hr : 1≤r) (fit : 2*r<i) (go : c r≤n) (up : n<T)
    (old : certAt p i w c z n r)
    (left : wants p i r (n+1) → certAt p i w c z (n+1) (r-1)) :
    certAt p i w c z (n+1) r := by
  have q := (ok.1 r hr).1
  have pos := (last_bounds p i r T ht).1
  have no : ¬halt p i n r :=
    fun bad => (Nat.not_lt.mpr (Nat.le_trans q go)) (last_after (by omega) up bad)
  obtain ⟨hx,b,g⟩ := nextBand (t:=2*n) hi (by omega) (by omega) hr fit
  let x := atX i (2*n+1) r
  have a : x+i=atX i (2*(n+1)) r := by
    unfold x
    rw [← jump,show 2*n+1+1=2*(n+1) by omega]
  have edge : x+i-2=atX i (2*(n+1)) (r-1) := by
    rw [a];unfold atX;omega
  have prev : x-i=atX i (2*n) r := by unfold x;rw [jump,Nat.add_sub_cancel]
  have o : Fits (scan p i w (x-i)) (model p i c z n r) := by rw [prev];exact old
  have before : ¬p.E (i-1) (x+i-1) →
      Fits (scan p i w (x+i-2)) (model p i c z (n+1) (r-1)) := by
    rw [edge,a]
    exact left
  have result := synthetic_step l d hi hx b g (fun v => no (.inl v))
    (Classical.byContradiction fun v => no (.inr v)) o before
  unfold certAt
  rw [model_update ok hr go up]
  unfold wants
  rw [←a]
  exact result

def sampledMask (p : Field) (i w : Nat) (c : Nat → Nat) (z : Word) :=
  ∀ r, 1≤r → 2*r<i → Fits (scan p i w (atX i (2*c r) r)) (z r)

theorem preserve_scan (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (input : sampledMask p i w c z)
    (up : n≤T) (r : Nat) (hr : 1≤r) (fit : 2*r<i) (go : c r≤n) :
    certAt p i w c z n r := by
  induction n generalizing r with
  | zero =>
    have h := (ok.1 r hr).1
    have h' := (last_bounds p i r T ht).1
    omega
  | succ t ih =>
    induction r with
    | zero => omega
    | succ j before =>
      by_cases same : c (j+1)=t+1
      · change certAt p i w c z (t+1) (j+1)
        rw [←same]
        unfold certAt
        rw [init_model]
        exact input _ hr fit
      have le : c (j+1)≤t := by omega
      refine forward l d hi ht ok hr fit le up (ih (by omega) _ hr fit le) ?_
      intro need
      rw [Nat.add_sub_cancel]
      have pos : 1≤j := by
        by_cases isZero : j=0
        · subst j
          exact (ok.2.2 _ (Nat.lt_succ_of_le le) up need).elim
        omega
      have h := ok.2.1 j pos
      exact before pos (by omega) (by omega)

theorem dominance (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (input : sampledMask p i w c z)
    (ha : 1≤a) (fit : 2*(a+h)<i) :
    changes (model p i c z T) a h ≤ estimate p i w (2*T) a h := by
  apply ceiling_ge
  intro r lo up mark
  exact pin (preserve_scan l d hi ht ok input (Nat.le_refl T) r (by omega)
    (by omega) (ok.1 r (by omega)).2) mark

#print axioms forward
#print axioms preserve_scan
#print axioms dominance
end
end BCert.Second.Trace
