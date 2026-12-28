import WarmGame
import SecondRules

namespace BCert.Row12.Warm
open BCert.Second
open Interrupt Progression
variable {L : Set Pos} {i j k v w : ℕ}

/- Row12Rules.stepE and stepH work as soon as the two variable
   heaps are ordered. Keep the full subtraction move in the odd pair. -/
theorem innerE (law : IsPSet L) (hi : 2 ≤ i) (hj : i<j) :
    E L i j ↔ ¬E L (i-1) j ∧ ¬E L i (j-1) ∧ ¬E L i (j-i) ∧ ¬H L i (j-1) := by
  unfold E H
  rw [fullRule law (by omega) (by omega),
      show 2*i-2=2*(i-1) by omega,show 2*i-1=2*(i-1)+1 by omega,
      show 2*j-2*i=2*(j-i) by omega,show 2*j-2=2*(j-1) by omega,
      show 2*j-1=2*(j-1)+1 by omega]
  constructor
  · rintro ⟨A,_,_,B,C,D⟩
    exact ⟨A,C,B,D⟩
  · rintro ⟨A,B,C,D⟩
    exact ⟨A,mixedBan law (by omega) (by omega),same law (by omega) (by omega) (by omega),C,B,D⟩

theorem innerH (law : IsPSet L) (hi : 2 ≤ i) (hj : i<j) :
    H L i j ↔ (j/i)%2=1 ∧ ¬D L (i-1) j ∧ ¬H L (i-1) j ∧ ¬H L i (j-1) ∧ ¬E L i j := by
  unfold H D E
  rw [fullRule law (by omega) (by omega),oddQuot law (by omega),
      show 2*i-2=2*(i-1) by omega,show 2*i-1=2*(i-1)+1 by omega,
      show 2*j+1-2*i=2*(j-i)+1 by omega,show 2*j+1-2=2*(j-1)+1 by omega,
      show 2*j+1-1=2*j by omega]
  constructor
  · rintro ⟨A,B,C,_,D,G⟩
    exact ⟨C,B,A,D,G⟩
  · rintro ⟨C,B,A,D,G⟩
    have q := Nat.add_div_right (j-i) (show 0 < i by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    exact ⟨A,B,C,evenBan law (by omega) (by omega),D,G⟩


def field (L : Set Pos) : Field := ⟨E L,H L,D L⟩

theorem secondLaws (law : IsPSet L) : Second.Laws (field L) :=
  ⟨fun h j => innerE law h j,fun h j => innerH law h j,fun h j => evenBan law h j⟩

theorem flipE (L : Set Pos) (i j : ℕ) : E L i j ↔ E L j i :=
  exchange L _ _

theorem banE (law : IsPSet L) (lo : 2 ≤ i) (lt : i<j) (h : E L (j-i) i) :
    ¬E L i j :=
  fun z => ((innerE law lo lt).mp z).2.2.1 ((flipE L _ _).mpr h)

theorem banD (law : IsPSet L) (lo : 1 ≤ i) (lt : i<j) (h : H L (j-i) i) :
    ¬D L i j := by
  intro z
  have q := ((fullRule law (by omega : 2<2*i+1)
    (by omega : 2*i+1<2*j+1)).mp z).2.2.2.1
  rw [show 2*j+1-(2*i+1)=2*(j-i) by omega,exchange] at q
  exact q h

theorem liftPair (law : IsPSet L) (hi : 0 < i) (hv : Early.onset i ≤ v)
    (small : v≤w) (eq : w ≡ v [MOD 2*i]) :
    (E L i w ↔ E L i v) ∧ (H L i w ↔ H L i v) := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add small).mp eq.symm
  rw [ht]
  clear ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have q := Early.shifts law hi (by omega : Early.onset i ≤ v+2*i*t)
    exact ⟨q.1.trans ih.1,q.2.1.trans ih.2⟩

theorem small (law : IsPSet L) (big : 139≤k) (md : 70 ∣ k+1) :
    E L 10 (2*k) ∧ E L 14 (2*k) ∧ H L 14 (2*k-2) := by
  obtain ⟨a,b,c⟩ := anchors law
  obtain ⟨u,hu⟩ := md
  have a' := liftPair law (by decide : 0<10) (by decide : Early.onset 10 ≤ 58)
    (by omega : 58 ≤ 2*k) (by change (2*k)%20=58%20;omega)
  have b' := liftPair law (by decide : 0<14) (by decide : Early.onset 14 ≤ 110)
    (by omega : 110 ≤ 2*k) (by change (2*k)%28=110%28;omega)
  have c' := liftPair law (by decide : 0<14) (by decide : Early.onset 14 ≤ 108)
    (by omega : 108 ≤ 2*k-2) (by change (2*k-2)%28=108%28;omega)
  exact ⟨a'.1.mpr a,b'.1.mpr b,c'.2.mpr c⟩

theorem oddEntry (law : IsPSet L) (oi : i%2=1) (oj : j%2=1) (big : T i≤j) :
    E L i j := by
  have r := tail law (by omega : 0 < i) big
  rw [Phase,if_pos oi] at r
  exact r.1.mpr oj

theorem inputs (law : IsPSet L) (big : 139≤k) (md : 70 ∣ k+1) :
    Inputs (field L) (2*k) (2*k+10) := by
  obtain ⟨a,b,c⟩ := small law big md
  have w : ¬ E L 12 (2*k-1) := by
    have qi := tail law (by decide : 0<12) (by unfold T;norm_num;omega : T 12≤2*k-1)
    rw [Phase,if_neg (by decide),if_pos (by omega)] at qi
    exact qi.1
  have z := ((innerH law (by decide : 2≤14) (by omega : 14<2*k-2)).mp c).2.2.2.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact banE law (by omega) (by omega) (by rw [show 2*k+10-2*k=10 by omega];exact a)
  · exact banE law (by omega) (by omega)
      (by rw [show 2*k+10+4-2*k=14 by omega];exact b)
  · refine banE law (by omega) (by omega) ?_
    rw [show 2*k+10-(2*k-1)=11 by omega]
    exact oddEntry law (by decide) (by omega) (by unfold T;norm_num;omega)
  · refine banE law (by omega) (by omega) ?_
    rw [show 2*k+10+2-(2*k-1)=13 by omega]
    exact oddEntry law (by decide) (by omega) (by unfold T;norm_num;omega)
  · refine banE law (by omega) (by omega) ?_
    rw [show 2*k+10+4-(2*k-1)=15 by omega]
    exact oddEntry law (by decide) (by omega) (by unfold T;norm_num;omega)
  · refine banE law (by omega) (by omega) ?_
    rw [show 2*k+10+2-(2*k-3)=15 by omega]
    exact oddEntry law (by decide) (by omega) (by unfold T;norm_num;omega)
  · refine banD law (by omega) (by omega) ?_
    rw [show 2*k+10+2-(2*k-2)=14 by omega]
    exact c
  · change ¬E L _ _
    rw [show 2*k+10+1-(2*k-1)=12 by omega,flipE]
    exact w
  · change ¬E L _ _
    rw [show 2*k+10+2-(2*k-2)=14 by omega,flipE]
    exact z

theorem noEarly (law : IsPSet L) (big : 139≤k) (md : 70 ∣ k+1) :
    ¬(E L (2*k) (col (2*k) 4 2) ∧ ¬E L (2*k) (col (2*k) 5 2) ∧
       E L (2*k) (col (2*k) 6 2) ∧ ¬E L (2*k) (col (2*k) 7 2)) := by
  rintro ⟨a,b,c,d⟩
  unfold col at a b c d
  apply noPattern (secondLaws law) (by omega) (by omega) (by omega) (inputs law big md)
  · rw [show 2*k+(2*k+10)-2=2*k*2+2*4 by omega]
    exact a
  · rw [show 2*k+(2*k+10)=2*k*2+2*5 by omega]
    exact b
  · rw [show 2*k+(2*k+10)+2=2*k*2+2*6 by omega]
    exact c
  · rw [show 2*k+(2*k+10)+4=2*k*2+2*7 by omega]
    exact d

#print axioms secondLaws
#print axioms inputs
#print axioms noEarly
end BCert.Row12.Warm
