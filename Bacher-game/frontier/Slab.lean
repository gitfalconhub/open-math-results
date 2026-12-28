import Row12Period

/-! A synchronized odd quotient of the current row and an even
    quotient at its right endpoint in the previous row suffice
    for the periodic regime. -/
namespace BCert.Row12.Sync
variable {L : Set Pos} {m b j : ℕ}

/- All odd-quotient input from the preceding slab is controlled
    before the first time at which the odd-odd bit must be pinned. -/
set_option maxHeartbeats 1200000 in
theorem fromAnchor {c : ℕ} (R : Rules L) (hm : 3 ≤ m) (om : m%2=1) (hb : 4 ≤ b) (eb : b%2=0)
    (prev : ∀ t ≥ m*(b-1), Phase L (m-1) t)
    (cb : m*b ≤ c) (ec : c%2=0) (init : ¬D L m c) (hj : m*b ≤ j) :
    (E L m j ↔ j%2=1) ∧ (c ≤ j → (D L m j ↔ j%2=1)) ∧ ¬H L m j := by
  have splitN : m*b=m*(b-1)+m := by
    conv => lhs; arg 2; rw [show b=b-1+1 by omega]
    rw [Nat.mul_succ]
  have big : 2*m < m*(b-1)-1 := by
    have h := Nat.mul_le_mul_left m (show 3 ≤ b-1 by omega)
    omega
  have ep : (m*b)%2=0 := by rw [Nat.mul_mod,eb,mul_zero]; decide
  have off (t : ℕ) (ht : m*(b-1) ≤ t) (odd : t%2=1) :
      ¬E L (m-1) t ∧ ¬D L (m-1) t ∧ ¬H L (m-1) t := by
    have h := prev t ht
    rwa [Phase,if_neg (by omega),if_pos odd] at h
  have ban (t : ℕ) (ht : m*(b-1)-1 ≤ t) (et : t%2=0) : ¬H L m t := by
    by_cases lo : t < m*(b-1)
    · intro x
      have a := ((R.middle (by omega : 2 ≤ m) (by omega : 2*m < t)).mp x).1
      have q : t/m=b-2 := by
        have u : m*(b-1)=m*(b-2)+m := by
          rw [← Nat.mul_succ,show (b-2).succ=b-1 by omega]
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        rw [Nat.mul_comm,show b-2+1=b-1 by omega]
        omega
      omega
    have h := prev t (by omega)
    rw [Phase,if_neg (by omega),if_neg (by omega)] at h
    intro v
    have a := (R.middle (by omega : 2 ≤ m) (by omega : 2*m < t)).mp v
    exact a.2.1 (h.2.2.mpr a.2.2.1)
  have empty (t : ℕ) (lo : m*(b-1) < t) (up : t ≤ m*b) (ev : t%2=0) : ¬E L m t := by
    intro e
    have g := (R.left (by omega : 2 ≤ m) (by omega : 2*m < t)).mp e
    have no := off (t-1) (by omega) (by omega)
    have q : (t-1)/m=b-1 := Nat.div_eq_of_lt_le
      (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm,show b-1+1=b by omega]; omega)
    exact g.2.2.2 ((R.middle (by omega) (by omega)).mpr
      ⟨by rw [q]; omega,no.2.1,no.2.2,ban _ (by omega) (by omega),g.2.1⟩)
  induction j using Nat.strong_induction_on with
  | h t ih =>
    have prior (s : ℕ) (hs : s < t) (bound : m*b ≤ s) :
        (E L m s ↔ s%2=1) ∧ (c ≤ s → (D L m s ↔ s%2=1)) ∧ ¬H L m s :=
      ih s hs bound
    by_cases ev : t%2=0
    · have hh : ¬H L m t := ban _ (by omega) ev
      have en : ¬E L m t := by
        by_cases eq : t=m*b
        · exact empty _ (by omega) (by omega) ev
        intro e
        exact ((R.left (by omega : 2 ≤ m) (by omega : 2*m < t)).mp e).2.1
          ((prior (t-1) (by omega) (by omega)).1.mpr (by omega))
      have dn (ct : c ≤ t) : ¬D L m t := by
        by_cases eq : t=c
        · rwa [eq]
        intro d
        exact ((R.right (by omega : 2 ≤ m) (by omega : 2*m < t)).mp d).2.1
          (((prior (t-1) (by omega) (by omega)).2.1 (by omega)).mpr (by omega))
      exact ⟨iff_of_false en (by omega),fun ct => iff_of_false (dn ct) (by omega),hh⟩
    have odd : t%2=1 := by omega
    obtain ⟨a,d,_⟩ := off t (by omega) odd
    have last := prior (t-1) (by omega) (by omega)
    have lag : ¬E L m (t-m) := by
      by_cases yes : t-m ≤ m*b
      · exact empty _ (by omega) yes (by omega)
      intro e
      have v := (prior (t-m) (by omega) (by omega)).1.mp e
      omega
    have Ehere : E L m t := (R.left (by omega) (by omega)).mpr
      ⟨a,fun y => (by omega : ¬(t-1)%2=1) (last.1.mp y),lag,last.2.2⟩
    have hn : ¬H L m t :=
      fun z => ((R.middle (by omega : 2 ≤ m) (by omega : 2*m < t)).mp z).2.2.2.2 Ehere
    have Dhere (ct : c ≤ t) : D L m t := (R.right (by omega) (by omega)).mpr
      ⟨d,fun y => (by omega : ¬(t-1)%2=1) ((last.2.1 (by omega)).mp y),hn⟩
    exact ⟨iff_of_true Ehere odd,fun ct => iff_of_true (Dhere ct) odd,hn⟩

theorem slab (R : Rules L) (hm : 3 ≤ m) (om : m%2=1) (hb : 4 ≤ b) (eb : b%2=0)
    (prev : ∀ t ≥ m*(b-1), Phase L (m-1) t)
    (init : ¬D L m (m*b)) (hj : m*b ≤ j) : Phase L m j := by
  have ep : (m*b)%2=0 := by rw [Nat.mul_mod,eb,mul_zero]; decide
  have h := fromAnchor R hm om hb eb prev le_rfl ep init hj
  rw [Phase,if_pos om]
  exact ⟨h.1,h.2.1 hj,h.2.2⟩

theorem startD (R : Rules L) (hm : 3 ≤ m) (om : m%2=1) (hb : 4 ≤ b) (eb : b%2=0)
    (prev : Phase L (m-1) (m*b)) (q : (m*b/(m-1))%2=0) : ¬D L m (m*b) := by
  have ep : (m*b)%2=0 := by rw [Nat.mul_mod,eb,mul_zero]; decide
  rw [Phase,if_neg (by omega),if_neg (by omega)] at prev
  have top : D L (m-1) (m*b) :=
    prev.2.2.mpr (fun h => (by omega : ¬(m*b/(m-1))%2=1) (prev.2.1.mp h).1)
  have big : 2*m < m*b := by have := Nat.mul_le_mul_left m hb; omega
  exact fun h => ((R.right (by omega : 2 ≤ m) big).mp h).1 top

theorem evenQuotient (hm : 3 ≤ m) (eb : b%2=0) (sm : b < m-1) :
    (m*b/(m-1))%2=0 := by
  have a : m*b = (m-1)*b + b := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (by
      have := Nat.mul_le_mul_right b (show 1 ≤ m by omega)
      omega)]
  rw [a,Nat.mul_add_div (by omega),Nat.div_eq_of_lt sm,add_zero,eb]

#print axioms fromAnchor
#print axioms slab
#print axioms startD
#print axioms evenQuotient
end BCert.Row12.Sync
