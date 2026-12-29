import ClassGame

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A common bound on every finite choice of affine rows. -/
open Row12 Row12.Progression Row12.UnitRows
variable {ι : Type} {labels : ι → Label} {L : Set Pos}
variable {l : Label} {d a x h z j : ℕ}

def offered (L : Set Pos) (l : Label) (d a x j : ℕ) :=
  ∃ z, l.row (a+d*j) ≡ z [MOD 2*l.row x] ∧ hit L (l.row x) z

theorem draws (law : IsPSet L) (i : ι)
    (div : 2*(labels i).row x ∣ (labels i).slope*d*h)
    (b : offered L (labels i) d a x j) :
    link (game labels) i x ((cellAt d a).child h j) := by
  let k := (labels i).row x
  have pk : 0<k := Nat.lt_of_le_of_lt (Nat.zero_le _) ((labels i).large x)
  obtain ⟨w,eq,pw,f,g⟩ := b
  refine ⟨spot 1 k w,?_⟩
  intro y big m
  have s := (test law (by decide : 0<1) pk pw).mpr ⟨f,g⟩
  have z := carry (by decide : 0<1) pk (lt_trans big ((labels i).large y))
    (((labels i).shift m div).trans eq) s
  simpa only [Nat.one_mul,k,game] using z

def clear (L : Set Pos) (l : Label) (d a x E : ℕ) :=
  ∀ h, 0<h → 2*l.row x ∣ l.slope*d*h →
    E*number (offered L l d a x) h < h

theorem joint [Fintype ι] (law : IsPSet L) (none : ¬Family) (labels : ι → Label)
    (E B : ℕ) (he : 0<E) (hb : 0<B) :
    ∃ M, 0<M ∧ ∀ d, 0<d → M ∣ d → ∃ skip : ℕ → Prop,
      B*number skip d < d ∧ ∀ a, a<d → ¬skip a → ∀ x, (cellAt d a).has x →
        ∀ i, clear L (labels i) d a x E := by
  obtain ⟨M,hm,f⟩ := master (R:=game labels) (fun c => none (family c)) he B hb
  refine ⟨M,hm,?_⟩
  intro d pd div
  obtain ⟨s,b,w⟩ := f d pd div
  refine ⟨s,b,?_⟩
  intro a ha q x hx i m pm dvd
  exact lt_of_le_of_lt (Nat.mul_le_mul_left E
    (number_mono (fun j _ v => draws law i dvd v))) (w a ha q x hx i m pm)

#print axioms draws
#print axioms joint
end
end BCert.Cylinder
