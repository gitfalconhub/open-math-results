import PackedBuild

/- A finite certificate for an infinite arithmetic slice of a game table.
   The varying pile is d*i+r. Other piles are multiples of d, represented
   by their quotients. The two endpoint windows have width h. -/
namespace BCert.Stride

abbrev Grid := Std.HashMap (List ℕ) ℕ

def core (d : ℕ) (c : List ℕ) := c.map (d * ·)
def extend (d : ℕ) (e : Edge) : Edge := (core d e.1,d*e.2)
def game (d r i : ℕ) (c : List ℕ) : Pos := ↑((d*i+r)::core d c)
def read (g : Grid) : Packed.Read := fun c => g[c]?

def rowOK (b : Book) (g : Grid) (d r h a p : ℕ) (c : List ℕ) (z : ℕ) : Bool :=
  (c.all fun j => decide (0 < j ∧ j ≤ h)) &&
  (edges (core d c) == (edges c).map (extend d)) &&
  ((List.range (h+1)).all fun i =>
    peek b ((d*i+r)::core d c) == some (z.testBit i)) &&
  Packed.high (read g) c h (a+p-1) z &&
  ((List.range' (a-h) h).all fun i => z.testBit (i+p) == z.testBit i)

def certified (b : Book) (g : Grid) (d r h a p : ℕ) : Bool :=
  decide (0 < d ∧ h < a ∧ h ≤ p ∧ 0 < p) &&
  g.toList.all (fun q => rowOK b g d r h a p q.1 q.2)

/-- The live column i and a stored representative j. We allow the
    last h columns before a as well, so the relation survives one move. -/
def Fits (h a p i j : ℕ) : Prop :=
  j < a+p ∧ ∃ t : ℕ, i=j+p*t ∧ (t=0 ∨ a ≤ j+h)

variable {d r h a p i j z B : ℕ} {b : Book} {g : Grid}
  {c : List ℕ} {e : Edge} {L : Set Pos}

theorem prepare (hp : h ≤ p) (le : h < a) (m : Fits h a p i j)
    (overlap : ∀ x ∈ List.range' (a-h) h, z.testBit (x+p) = z.testBit x) :
    ∃ l t : ℕ, i=l+p*t ∧ l<a+p ∧ (t=0 ∨ a≤l) ∧ z.testBit j=z.testBit l := by
  obtain ⟨hj,t,eq,v⟩ := m
  by_cases good : t=0 ∨ a≤j
  · exact ⟨j,t,eq,hj,good,rfl⟩
  cases t with
  | zero => exact (good (Or.inl rfl)).elim
  | succ t =>
    rw [Nat.mul_succ] at eq
    exact ⟨j+p,t,by omega,by omega,Or.inr (by omega),
      (overlap j (memRange (by omega) (by omega))).symm⟩

theorem edge_le (bound : ∀ k ∈ c, 0 < k ∧ k ≤ h) (m : e ∈ edges c) :
    e.2 ≤ h := by
  simp only [edges,List.mem_append,List.mem_map] at m
  rcases m with ⟨_,_,rfl⟩|⟨k,hk,rfl⟩
  · exact Nat.zero_le _
  exact (bound k hk).2

theorem moves (pd : 0 < d) (bound : ∀ k ∈ c, 0 < k ∧ k ≤ h)
    (large : h < i) (ok : edges (core d c) = (edges c).map (extend d)) (s : Pos) :
    Move (game d r i c) s ↔ ∃ u ∈ edges c, game d r (i-u.2) u.1 = s := by
  have info : ∀ v ∈ core d c, 0 < v ∧ v < d*i+r := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have lo := bound j hj
    have big := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt lo.2 large) pd
    exact ⟨Nat.mul_pos pd lo.1,by omega⟩
  have eq (u : Edge) (hu : u ∈ edges c) :
      target (d*i+r) (extend d u) = game d r (i-u.2) u.1 := by
    have le := Nat.mul_le_mul_left d ((edge_le bound hu).trans large.le)
    change (↑(((d*i+r)-d*u.2)::core d u.1) : Pos) = _
    unfold game
    rw [Nat.mul_sub,show d*i+r-d*u.2=d*i-d*u.2+r by omega]
  have pos : 0 < d*i+r := by have := Nat.mul_pos pd (by omega : 0 < i);omega
  unfold game
  rw [edge_iff _ _ (fun v hv => (info v hv).1) (fun v hv => (info v hv).2) pos,ok]
  constructor
  · rintro ⟨u,hu,hit⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨v,hv,(eq v hv).symm.trans hit⟩
  rintro ⟨u,hu,hit⟩
  exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,(eq u hu).trans hit⟩

#print axioms prepare
#print axioms moves
end BCert.Stride
