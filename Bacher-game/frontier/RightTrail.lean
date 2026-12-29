import RightSum

/-! Keep an auxiliary rise only along a diagonal of rises ending
at a real drop by the final time. The extension of the ray outside
the physical interval shrinks by one site per time step. -/
namespace BCert.RightFlow
open Window Window.Directed Window.Runs
open Classical
noncomputable section

abbrev Rows := Nat → Word

def spark (b : Rows) (j e : Nat) := ¬ b j e ∧ b j (e+1)

def trail (w b : Rows) (n T j e : Nat) :=
  ∃ t r, j ≤ t ∧ t ≤ T ∧ r<n ∧ t+r=j+e ∧ dropAt (w t) r ∧
    ∀ u, j ≤ u → u ≤ t → spark b u (j+e-u)

def frame (w b : Rows) (n T j : Nat) : Frame :=
  ⟨w j,trail w b n T j⟩

variable {w b : Rows} {n T j e : Nat}

theorem trail.start (h : trail w b n T j e) : spark b j e := by
  obtain ⟨t,r,le,_,_,_,_,g⟩ := h
  have q := g j (Nat.le_refl _) le
  rwa [show j+e-j=e by omega] at q

theorem here (h : j ≤ T) (inside : e < n) (real : dropAt (w j) e)
    (hit : spark b j e) : trail w b n T j e := by
  refine ⟨j,e,(Nat.le_refl _),h,inside,rfl,real,?_⟩
  intro u l r
  rw [show u=j by omega,show j+e-j=e by omega]
  exact hit

theorem trail.extend (h : trail w b n T (j+1) e) (hit : spark b j (e+1)) :
    trail w b n T j (e+1) := by
  obtain ⟨t,r,le,lt,inside,eq,real,g⟩ := h
  refine ⟨t,r,by omega,lt,inside,by omega,real,?_⟩
  intro u l r
  by_cases h' : u=j
  · rw [h',show j+(e+1)-j=e+1 by omega]
    exact hit
  rw [show j+(e+1)=j+1+e by omega]
  exact g u (by omega) r

theorem trail.end_drop (h : trail w b n T T e) : dropAt (w T) e := by
  obtain ⟨t,r,le,lt,_,eq,real,_⟩ := h
  rwa [show t=T by omega,show r=e by omega] at real

theorem begins (w b : Rows) (n T j e : Nat) :
    ((frame w b n T (j+1)).aux e ∧ ¬ (frame w b n T j).aux (e+1)) ↔
    (trail w b n T (j+1) e ∧ ¬ spark b j (e+1)) := by
  exact ⟨fun h => ⟨h.1,fun s => h.2 (trail.extend h.1 s)⟩,
    fun h => ⟨h.1,fun t => h.2 (trail.start t)⟩⟩

def count (w b : Rows) (n T t : Nat) :=
  mass (frame w b n T t) n (n+(T-t))

theorem final (w b : Rows) (n T : Nat) :
    count w b n T T = drops (w T) 0 n := by
  unfold count mass drops
  rw [Nat.sub_self,Nat.add_zero]
  have q (i : Nat) (fit : i ≤ n) :
      total (fun e => bit (mark (frame w b n T T) n e)) 0 i =
      total (fun e => bit (dropAt (w T) e)) 0 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have same : mark (frame w b n T T) n i ↔ dropAt (w T) i :=
        ⟨fun h => h.elim And.right trail.end_drop,fun h => .inl ⟨fit,h⟩⟩
      rw [total,total,ih (by omega)]
      simp only [Nat.zero_add,same]
  exact q _ (Nat.le_refl _)

#print axioms begins
#print axioms final
end
end BCert.RightFlow
