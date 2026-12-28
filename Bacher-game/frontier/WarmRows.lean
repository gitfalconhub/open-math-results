namespace BCert.Warm

/-!
A small table for a few fixed losing positions. There is no trusted
solver. A natural number holds the Boolean values for one row, and the
kernel checks every position on the triangle against the recurrence.
-/
def record : Nat → Nat
  | 0 => 1797329777810042652977801005801308711575809628169371498740240683281
  | 1 => 224666222226255331622225125725163588946976203521171437342530085410
  | 2 => 449332444452510663244450251450327177893952407042342874685060170820
  | 3 => 898664888905021326488900502900654355787904814084685749370120341640
  | 4 => 118940941178605763800001537148616017677810931275914290357810045217
  | 5 => 211450562095299135644447177153095142538330544490514293969440079890
  | 6 => 449332444452510663244450251450327177893952407042342874685060170308
  | 7 => 898664888905021326488900502900654355787904814084685749370120341640
  | 8 => 217672721145282403011416561500255772948626749715064933456381289489
  | 9 => 13987002161945857221617128449815631996698907612213007772297593410
  | 10 => 449332444452510663244450251450327177893952407042342874685060434180
  | 11 => 898664888905021326488900502900654355787904814084685749370119791752
  | 12 => 1804348883605737230094629127864481994315671223007230894390678683649
  | 13 => 210628010634866177388568881598817023467253013845452646041654921490
  | 14 => 449332444452510663244450251450327177893952407042342874685060039748
  | 15 => 898664888905021326488900502900654355787904814084685749369979310216
  | 16 => 224638797568767041913312941752662539025381137991346004815455191313
  | 17 => 54849314976579417824367945002099843190131059650865053860774434
  | 18 => 449332444452510663244450251450327177893952407042342874703314096196
  | 19 => 898664888905021326488900502900654355787904814084685749333606540424
  | 20 => 438801633555170319332105256656811810949100911218987123190268161
  | 21 => 224666221389512766308688796131605562470974757636537392468509364754
  | 22 => 449332444452510663244450251450327177893952407042342874538997728324
  | 23 => 898664888905021326488900502900654355787904814084685739987764840584
  | 24 => 211061777640414530610245851049569456116394880333976996398088851473
  | 25 => 14041638837023388926697335835837523665422457988786312078115873058
  | 26 => 449332444452510663244450251450327177893952407042343965666962588740
  | 27 => 898664888905021326488900502900654355787904814084683490421803387016
  | 28 => 1909662875950493400548708223190831240167442300641487138593016123393
  | _ => 0

def bit (a b : Nat) := (record (min a b)).testBit (max a b)

def avoid (x y : Nat) := (x%2 == y%2 || (x%2 == 0 && (y/x)%2 == 1))

def rule (x y : Nat) : Bool :=
  if x < 2 then y%4 == x
  else avoid x y && !(bit (x-1) y || bit (x-2) y || bit x (y-1) || bit x (y-2) || bit x (y-x))

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | u+1 => f u && scan f u

def row (x : Nat) := scan (fun y => decide (y<x) || (bit x y == rule x y)) 221

set_option maxRecDepth 4000
set_option maxHeartbeats 2400000 in
theorem test : scan row 29 = true := by decide +kernel

theorem scan_at {f : Nat → Bool} {n i : Nat} (h : scan f n = true) (hi : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases e : i=n
    · exact e.symm ▸ a
    exact ih b (by omega)

def Accept (x y : Nat) : Prop := x%2=y%2 ∨ (x%2=0 ∧ (y/x)%2=1)

def Outcome (p : Nat → Nat → Prop) (x y : Nat) :=
  if x<2 then y%4=x
  else Accept x y ∧ ¬p (x-1) y ∧ ¬p (x-2) y ∧ ¬p x (y-1) ∧ ¬p x (y-2) ∧ ¬p x (y-x)

structure Laws (p : Nat → Nat → Prop) : Prop where
  swap : ∀ x y, p x y ↔ p y x
  step : ∀ x y, x ≤ y → (p x y ↔ Outcome p x y)

theorem checked {x y : Nat} (h : x≤y) (hx : x≤28) (hy : y≤220) :
    bit x y = true ↔ Outcome (fun a b => bit a b = true) x y := by
  have dx := scan_at test (by omega : x < 29)
  have ey := scan_at dx (by omega : y < 221)
  have a : bit x y = rule x y := by simpa [Nat.not_lt.mpr h] using ey
  rw [a]
  unfold Outcome rule
  split
  · simp
  simp [avoid, Accept, Bool.not_eq_true, and_assoc]

variable {p : Nat → Nat → Prop}

/-- Only the stored triangle is needed. The smaller argument stays
    at most 28 after every legal move. -/
theorem exactBit (l : Laws p) (a b : Nat) (ha : a≤220) (hb : b≤220)
    (small : a≤28 ∨ b≤28) : p a b ↔ bit a b = true := by
  suffices ∀ n x y : Nat, x+y = n → x≤220 → y≤220 → (x≤28 ∨ y≤28) →
      (p x y ↔ bit x y = true) from this _ a b rfl ha hb small
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ordered (x y : Nat) (e : x+y=n) (h : x≤y) (sx : x≤28) (sy : y≤220) :
        p x y ↔ bit x y = true := by
      rw [l.step x y h,checked h sx sy]
      unfold Outcome
      split
      · exact Iff.rfl
      rw [ih _ (by omega : x-1+y<n) (x-1) y rfl (by omega) sy (Or.inl (by omega)),
          ih _ (by omega : x-2+y<n) (x-2) y rfl (by omega) sy (Or.inl (by omega)),
          ih _ (by omega : x+(y-1)<n) x (y-1) rfl (by omega) (by omega) (Or.inl sx),
          ih _ (by omega : x+(y-2)<n) x (y-2) rfl (by omega) (by omega) (Or.inl sx),
          ih _ (by omega : x+(y-x)<n) x (y-x) rfl (by omega) (by omega) (Or.inl sx)]
    intro x y e sx sy sm
    by_cases h : x≤y
    · exact ordered x y e h (by omega) sy
    have eq : bit x y = bit y x := by unfold bit;rw [Nat.min_comm, Nat.max_comm]
    rw [l.swap x y,eq]
    exact ordered y x (by omega) (by omega) (by omega) sx

theorem anchors (l : Laws p) : p 20 116 ∧ p 28 220 ∧ p 28 217 := by
  refine ⟨(exactBit l 20 116 (by decide) (by decide) (by decide)).mpr ?_,
    (exactBit l 28 220 (by decide) (by decide) (by decide)).mpr ?_,
    (exactBit l 28 217 (by decide) (by decide) (by decide)).mpr ?_⟩
  all_goals decide +kernel

#print axioms test
#print axioms exactBit
#print axioms anchors
end BCert.Warm
