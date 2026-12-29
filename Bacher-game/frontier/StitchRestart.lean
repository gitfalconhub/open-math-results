import StitchRefine
namespace BCert.Stitch
open Second Window
variable {p : Field} {i v : Nat}

/-- The same three boundary modes suffice when the boundary is
    internal to a simulated tile, including those starting with
    arbitrary compatible columns. -/
theorem reset (d : DLaws p) (hi : 4≤i) (hv : 2*i+2≤v)
    {c a h b : Prop} (hc : c → ¬p.E (i-1) (v-1))
    (ha : a → ¬p.E (i-1) (v+i-1) ∧ ¬c ∧ ¬b)
    (hh : h ↔ ¬Z p i (v+i-1) ∧ ¬b ∧ ¬a)
    (hb : b → ¬Z p i (v+i-2)) (u : Word) :
    ∃ x y, mode p i v x y ∧
      make p i v (closed p i v (u 0) c) (¬a ∧ ¬h) h = scan p i v u x y 0 := by
  let sw := (doubleZero p i (v+i) ∧ b) ∨ (¬doubleZero p i (v+i) ∧ a)
  obtain ⟨x,y,m,q⟩ := three d hi hv u c sw
  refine ⟨x,y,m,?_⟩
  have eq : entrance p i v c = c := propext ⟨And.left,fun h => ⟨h,hc h⟩⟩
  rw [←q,scan,eq]
  by_cases z : doubleZero p i (v+i)
  · have present := triple d hi (by omega) z.1 z.2
    have empty : (¬a ∧ ¬h) = quiet p i (v+i) c sw := by
      have zz := z.2
      simp only [quiet,sw,z,zz]
      apply propext
      grind only
    simp [make,empty,present]
  · have w : west p i (v+i) c sw = a := by
      simp only [west,sw,z]
      apply propext
      grind only
    have key : ¬Z p i (v+i-1) → ¬b := fun t r => z ⟨hb r,t⟩
    have e : (¬a ∧ ¬h) = quiet p i (v+i) c sw := by
      rw [quiet,w]
      apply propext
      grind only
    have b' : h = priorH p i (v+i) c sw := by
      rw [priorH,w]
      apply propext
      grind only
    rw [e,b']

def shift (u : Word) : Word := fun j => u (j+2)

theorem crop (d : DLaws p) (hi : 4≤i) (hv : 2*i+2≤v)
    (u : Word) (a b : Prop) :
    ∃ x y, mode p i (v+2) x y ∧
      ∀ j, scan p i v u a b (j+2) = scan p i (v+2) (shift u) x y j := by
  let s := scan p i v u a b
  have hc : (s 1).lower → ¬p.E (i-1) (v+2-1) := fun r => r.1
  have ha : (s 1).top → ¬p.E (i-1) (v+2+i-1) ∧ ¬(s 1).lower ∧ ¬(s 0).side := by
    rw [show v+2+i-1=v+1+i by omega]
    exact fun r => ⟨r.1,r.2.2,r.2.1.2⟩
  have hh : (s 1).side ↔ ¬Z p i (v+2+i-1) ∧ ¬(s 0).side ∧ ¬(s 1).top := by
    rw [show v+2+i-1=v+1+i by omega]
    rfl
  have hb : (s 0).side → ¬Z p i (v+2+i-2) := by
    rw [show v+2+i-2=v+i by omega]
    exact fun r => r.1
  obtain ⟨x,y,m,h⟩ := reset d hi (by omega) hc ha hh hb (shift u)
  refine ⟨x,y,m,fun j => ?_⟩
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show j.succ+2=(j+2)+1 by omega,scan,scan.eq_2 p i (v+2) (shift u) x y j,ih,
        show v+(j+2+1)=v+2+(j+1) by omega]
    simp only [shift,show j+1+2=j+2+1 by omega]

#print axioms reset
#print axioms crop
end BCert.Stitch
