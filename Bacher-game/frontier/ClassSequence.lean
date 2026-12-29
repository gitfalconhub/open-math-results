import ClassTail

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A colored relation on the nonnegative integers. At each stage
choose one center, a label and a future progression. The witness is
allowed to have a different period at every stage. -/

abbrev Relation (ι : Type) := ι → ℕ → ℕ → Prop

variable {ι : Type}

def link (R : Relation ι) (i : ι) (x : ℕ) (c : Cell) :=
  ∃ h, ∀ y, h<y → c.has y → R i x y

def abundant (R : Relation ι) (E : ℕ) (c : Cell) :=
  ∃ x, c.has x ∧ ∃ (i : ι) (d : ℕ), 0<d ∧
    d ≤ E*number (fun j => link R i x (c.child d j)) d

def clique (R : Relation ι) :=
  ∃ (i : ι) (f : ℕ → ℕ), StrictMono f ∧ ∀ a b, a<b → R i (f a) (f b)

structure State (R : Relation ι) (E : ℕ) where
  cell : Cell
  level : ℕ
  pos : 0<cell.step
  supply : live (abundant R E) cell

variable {R : Relation ι} {E : ℕ}

def goes (s : State R E) (z : ℕ × ι × State R E) :=
  s.level<z.1 ∧ s.cell.has z.1 ∧ s.cell.below z.2.2.cell ∧
  z.1≤z.2.2.level ∧ ∀ y, z.2.2.level<y → z.2.2.cell.has y → R z.2.1 z.1 y

theorem extend (s : State R E) (he : 0<E) :
    ∃ z, goes s z := by
  obtain ⟨u,v,w,b⟩ := escape s.supply s.pos s.level
  obtain ⟨c,rc,g,r⟩ := improve w he
  have f := Cell.trans v rc
  obtain ⟨x,a,i,d,hd,t⟩ := g
  have hx := b x (Cell.subset rc a)
  obtain ⟨j,hj,⟨h,v⟩,u⟩ := r d hd _ t
  refine ⟨⟨x,i,⟨c.child d j,h+x,Nat.mul_pos (Cell.pos f s.pos) hd,u⟩⟩,hx,Cell.subset f a,
    Cell.trans f ⟨d,j,hj,rfl⟩,by simp,?_⟩
  intro y b m
  apply v y _ m
  change h+x<y at b
  omega

theorem sequence (he : 0<E) (g : live (abundant R E) root) :
    ∃ (f : ℕ → ℕ) (color : ℕ → ι), StrictMono f ∧
      ∀ a b, a<b → R (color a) (f a) (f b) := by
  let pick (s : State R E) := Classical.choose (extend s he)
  let st (i : ℕ) := Nat.rec (motive := fun _ => State R E) ⟨root,0,by decide,g⟩
    (fun _ s => (pick s).2.2) i
  let f (i : ℕ) := (pick (st i)).1
  let c (i : ℕ) := (pick (st i)).2.1
  have m (i : ℕ) : goes (st i) (f i,c i,st (i+1)) :=
    Classical.choose_spec (extend (st i) he)
  have chain (i j : ℕ) (le : i≤j) :
      (st i).cell.below (st j).cell ∧ (st i).level≤(st j).level := by
    induction j, le using Nat.le_induction with
    | base => exact ⟨Cell.refl _,le_rfl⟩
    | succ j _ ih =>
        exact ⟨Cell.trans ih.1 (m j).2.2.1,
          ih.2.trans (le_trans (Nat.le_of_lt (m j).1) (m j).2.2.2.1)⟩
  refine ⟨f,c,strictMono_nat_of_lt_succ (fun i =>
    lt_of_le_of_lt (m i).2.2.2.1 (m (i+1)).1),?_⟩
  intro i j ij
  have h := chain (i+1) j ij
  exact (m i).2.2.2.2 (f j) (lt_of_le_of_lt h.2 (m j).1) (Cell.subset h.1 (m j).2.1)

#print axioms extend
#print axioms sequence
end
end BCert.Cylinder
