import ThreePinsWindow

/-! Three crossed tests suffice to prevent a 10 edge in the first sample.
The two quotient windows use relative columns 8 and 6 at the same site. -/

namespace BCert.Row12.LeftCertificate.ThreePins
variable {p : Field} {R S : Nat → Nat → Prop}

/-- Initial triangle signals from a proposed drop. -/
private theorem signals (w : Laws p R S) (r0 : R 2 8) (r2 : R 4 8)
    (left : p.T 2 4) (right : ¬p.T 2 6) :
    p.T 4 3 ∧ p.E 3 7 ∧ p.E 5 9 ∧ p.D 5 8 := by
  have e28 := (w.gateE 2 8 rfl r0).1
  have e48 := (w.gateE 4 8 rfl r2).1
  have t34 : ¬p.T 3 4 := ((w.obs 2 4 rfl).mp left).1
  have t25 : ¬p.T 2 5 := fun b => ((w.obs 2 5 rfl).mp b).2.2 left
  have t36 : p.T 3 6 := Classical.byContradiction fun b =>
    right ((w.obs 2 6 rfl).mpr ⟨b,e28,t25⟩)
  obtain ⟨_,e39,t35⟩ := (w.obs 3 6 rfl).mp t36
  have t45 : p.T 4 5 := Classical.byContradiction fun b =>
    t35 ((w.obs 3 5 rfl).mpr ⟨b,w.off 3 8 rfl rfl rfl,t34⟩)
  obtain ⟨_,e49,t44⟩ := (w.obs 4 5 rfl).mp t45
  have h38 : p.H 3 8 := Classical.byContradiction fun b =>
    e39 ((w.odd 3 9 rfl rfl).mpr ⟨e49,w.off 3 8 rfl rfl rfl,b⟩)
  obtain ⟨d48,h48,_,_⟩ := (w.mixed 3 8 rfl).mp h38
  have e59 : p.E 5 9 := Classical.byContradiction fun b =>
    e49 ((w.odd 4 9 rfl rfl).mpr ⟨b,e48,h48⟩)
  have h58 : ¬p.H 5 8 := (w.exclE 5 9 rfl e59).2.2
  have d58 : p.D 5 8 := by
    apply Classical.byContradiction
    intro no
    have h47 : p.H 4 7 := Classical.byContradiction fun b =>
      h48 ((w.mixed 4 8 rfl).mpr ⟨no,h58,b,e48⟩)
    exact d48 ((w.gateE 4 8 rfl r2).2 ⟨no,fun d => (w.exclD 4 7 rfl d).2.2 h47,h48⟩)
  have t54 : ¬p.T 5 4 := fun b => ((w.obs 5 4 rfl).mp b).2.1 e59
  have t43 : p.T 4 3 := Classical.byContradiction fun b =>
    t44 ((w.obs 4 4 rfl).mpr ⟨t54,e48,b⟩)
  have t33 : ¬p.T 3 3 := fun b => ((w.obs 3 3 rfl).mp b).1 t43
  have e37 : p.E 3 7 := Classical.byContradiction fun b =>
    t34 ((w.obs 3 4 rfl).mpr ⟨t44,b,t33⟩)
  exact ⟨t43,e37,e59,d58⟩

/-- The mixed pin converts a diagonal signal to an ordinary one. -/
private theorem lower (w : Laws p R S) (s6 : S 8 8) (t43 : p.T 4 3)
    (e37 : p.E 3 7) (e59 : p.E 5 9) (d58 : p.D 5 8) :
    p.E 6 7 ∧ p.E 7 9 := by
  have d88 := (w.gateH 8 8 rfl s6).1
  have d68 : ¬p.D 6 8 := (w.exclD 5 8 rfl d58).1
  have d57 : ¬p.D 5 7 := (w.exclD 5 8 rfl d58).2.1
  have h58 := (w.exclE 5 9 rfl e59).2.2
  have forces (h68 : p.H 6 8) : p.D 7 7 ∧ ¬p.H 7 8 := by
    obtain ⟨d78,h78,_,_⟩ := (w.mixed 6 8 rfl).mp h68
    exact ⟨Classical.byContradiction fun b =>
      d78 ((w.diagonal 7 8 rfl (.inl rfl)).mpr ⟨d88,b,h78⟩),h78⟩
  have e67 : p.E 6 7 := by
    apply Classical.byContradiction
    intro no
    have h57 : ¬p.H 5 7 := by
      intro h
      obtain ⟨_,_,x,y⟩ := (w.mixed 5 7 rfl).mp h
      exact y ((w.odd 5 7 rfl rfl).mpr ⟨no,w.off 5 6 rfl rfl rfl,x⟩)
    have d56 : ¬p.D 5 6 := by
      intro d
      have h46 : ¬p.H 4 6 := fun h => ((w.mixed 4 6 rfl).mp h).1 d
      have d46 : ¬p.D 4 6 := fun y => (w.exclD 4 6 rfl y).1 d
      have h36 := (w.exclE 3 7 rfl e37).2.2
      have h35 : p.H 3 5 := Classical.byContradiction fun b =>
        h36 ((w.mixed 3 6 rfl).mpr ⟨d46,h46,b,w.off 3 6 rfl rfl rfl⟩)
      obtain ⟨_,_,h34,e35⟩ := (w.mixed 3 5 rfl).mp h35
      have e45 : p.E 4 5 := Classical.byContradiction fun b =>
        e35 ((w.odd 3 5 rfl rfl).mpr ⟨b,w.off 3 4 rfl rfl rfl,h34⟩)
      have t41 : ¬p.T 4 1 := fun b => ((w.obs 4 1 rfl).mp b).2.1 e45
      have e46 : ¬p.E 4 6 := fun b => (w.exclE 4 6 rfl b).2.1 e45
      have t42 := ((w.obs 4 3 rfl).mp t43).2.2
      have t52 : p.T 5 2 := Classical.byContradiction fun b =>
        t42 ((w.obs 4 2 rfl).mpr ⟨b,e46,t41⟩)
      have e57 := ((w.obs 5 2 rfl).mp t52).2.1
      exact e57 ((w.odd 5 7 rfl rfl).mpr
        ⟨no,w.off 5 6 rfl rfl rfl,(w.exclD 5 6 rfl d).2.2⟩)
    have d67 : p.D 6 7 := Classical.byContradiction fun b =>
      d57 ((w.diagonal 5 7 rfl (.inl rfl)).mpr ⟨b,d56,h57⟩)
    have h68 : p.H 6 8 := Classical.byContradiction fun b =>
      h58 ((w.mixed 5 8 rfl).mpr ⟨d68,b,h57,w.off 5 8 rfl rfl rfl⟩)
    exact (w.exclD 6 7 rfl d67).1 (forces h68).1
  have e68 : ¬p.E 6 8 := fun b => (w.exclE 6 8 rfl b).2.1 e67
  have e69 := (w.exclE 5 9 rfl e59).1
  refine ⟨e67,?_⟩
  by_cases h68 : p.H 6 8
  · obtain ⟨d77,h78⟩ := forces h68
    have h88 : p.H 8 8 := Classical.byContradiction fun b =>
      h78 ((w.mixed 7 8 rfl).mpr
        ⟨d88,b,(w.exclD 7 7 rfl d77).2.2,w.off 7 8 rfl rfl rfl⟩)
    have e89 : ¬p.E 8 9 := fun b => (w.exclE 8 9 rfl b).2.2 h88
    exact (w.odd 7 9 rfl rfl).mpr ⟨e89,w.off 7 8 rfl rfl rfl,h78⟩
  exact Classical.byContradiction fun b =>
    e69 ((w.odd 6 9 rfl rfl).mpr ⟨b,e68,h68⟩)

theorem noDrop (w : Laws p R S) (r0 : R 2 8) (r2 : R 4 8)
    (s6 : S 8 8) (left : p.T 2 4) : p.T 2 6 := by
  apply Classical.byContradiction
  intro right
  obtain ⟨t43,e37,e59,d58⟩ := signals w r0 r2 left right
  obtain ⟨e67,e79⟩ := lower w s6 t43 e37 e59 d58
  have t72 : ¬p.T 7 2 := fun b => ((w.obs 7 2 rfl).mp b).2.1 e79
  have t61 : ¬p.T 6 1 := fun b => ((w.obs 6 1 rfl).mp b).2.1 e67
  have e68 : ¬p.E 6 8 := fun b => (w.exclE 6 8 rfl b).2.1 e67
  have t62 := (w.obs 6 2 rfl).mpr ⟨t72,e68,t61⟩
  have t52 : ¬p.T 5 2 := fun b => ((w.obs 5 2 rfl).mp b).1 t62
  have t63 : ¬p.T 6 3 := fun b => ((w.obs 6 3 rfl).mp b).2.2 t62
  have t53 : ¬p.T 5 3 := ((w.obs 4 3 rfl).mp t43).1
  exact t53 ((w.obs 5 3 rfl).mpr ⟨t63,w.off 5 8 rfl rfl rfl,t52⟩)

theorem firstSample {L : Set Pos} {k s : ℕ} (law : IsPSet L) (lo : 5 ≤ s)
    (big : (2*(s-3)+20)^2 ≤ 2*(k+1))
    (one : E L (2*s) (2*k)) (two : E L (2*(s+1)) (2*(k-1)))
    (three : H L (2*(s+3)) (2*(k-3))) :
    Travel.sample L k 1 (s-1) → Travel.sample L k 1 s := by
  have W : Pin.Window (2*(k+1)) (s-3) := ⟨by omega,big,by omega⟩
  have h := Pin.room W
  change 2*(2*(s-3)+20) ≤ 2*(k+1) at h
  have a : Pin.ordinary L (2*(k+1)) (s-3) 2 8 := by
    unfold Pin.ordinary
    rw [show 2*(s-3)-4+8+2=2*s by omega, show 2*(k+1)-2=2*k by omega]
    exact one
  have b : Pin.ordinary L (2*(k+1)) (s-3) 4 8 := by
    unfold Pin.ordinary
    rw [show 2*(s-3)-4+8+4=2*(s+1) by omega, show 2*(k+1)-4=2*(k-1) by omega]
    exact two
  have c : Pin.mixed L (2*(k+1)) (s-3) 8 8 := by
    unfold Pin.mixed
    rw [show 2*(s-3)-4+8+8=2*(s+3) by omega, show 2*(k+1)-8=2*(k-3) by omega]
    exact three
  have p := noDrop (application law W) a b c
  simp only [Pin.array] at p
  rw [show 2*(k+1)-2=2*k by omega,
      show 2*(2*(k+1))+(2*(s-3)-4)+4=2*k*(2*1)+2*(s-1) by omega,
      show 2*(2*(k+1))+(2*(s-3)-4)+6=2*k*(2*1)+2*s by omega] at p
  exact p

#print axioms noDrop
#print axioms firstSample
end BCert.Row12.LeftCertificate.ThreePins
