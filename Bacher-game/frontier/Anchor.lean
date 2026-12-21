import Strategy
import Mathlib.Data.Finset.Max

/- Formalization of Ho2ru's anchored parity rules (A) and (B) from
   Left to Solve board #2625693 for MathOverflow 401753. -/
namespace BCert.Anchor
open Multiset

variable {L : Set Pos} {s t : Pos}

/-- The multiset consists of odd piles, contains 1 and has the given length parity. -/
def Core (s : Pos) (j : ℕ) : Prop :=
  1 ∈ s ∧ (∀ a ∈ s, a%2=1) ∧ s.card%2=j

def Safe (s : Pos) : Prop :=
  Core s 1 ∨ ∃ e c, s=e ::ₘ c ∧ Core c 1 ∧ e%2=0 ∧ ∀ x ∈ c, x<e

private theorem cut {d : ℕ} (hd : 1<d) (h : 1∈s) :
    Move (d ::ₘ s) ((d-1) ::ₘ s) :=
  ⟨d,1,cons_le_cons d (singleton_le.mpr h),by decide,hd.le,
    by rw [if_neg hd.ne',erase_cons_head]⟩

private theorem add_odd {x : ℕ} (a : Core s 0) (h : x%2=1) : Core (x ::ₘ s) 1 := by
  refine ⟨mem_cons.mpr (Or.inr a.1),?_,by rw [card_cons];have := a.2.2;omega⟩
  intro z hz
  rcases mem_cons.mp hz with rfl|m
  · exact h
  exact a.2.1 z m

private theorem move_core (A : Core s 1) (m : Move s t) :
    ∃ c : Pos, Core c 0 ∧ c≤s ∧ (t=c ∨
      ∃ d, t=d ::ₘ c ∧ 1<d ∧ d%2=0 ∧ ∃ a ∈ s, d<a) := by
  obtain ⟨a,b,sel,hb,le,rfl⟩ := m
  have ha : a∈s := mem_of_le sel (by simp)
  have keep : b ∈ s.erase a := by
    have J : a ::ₘ b ::ₘ 0 ≤ a ::ₘ s.erase a := by rw [cons_erase ha];exact sel
    exact singleton_le.mp ((cons_le_cons_iff _).mp J)
  have one : 1∈s.erase a := by
    by_cases eq : 1=a
    · rw [show b=1 by omega] at keep
      exact keep
    exact (mem_erase_of_ne eq).mpr A.1
  have rem : Core (s.erase a) 0 :=
    ⟨one,fun z hz => A.2.1 z (mem_of_mem_erase hz),
      by rw [card_erase_of_mem ha,Nat.pred_eq_sub_one];have := A.2.2;omega⟩
  refine ⟨_,rem,erase_le _ _,?_⟩
  split
  · exact Or.inl rfl
  have oa := A.2.1 _ ha
  have ob := A.2.1 _ (mem_of_mem_erase keep)
  exact Or.inr ⟨a-b,rfl,by omega,by omega,a,ha,by omega⟩

private theorem from_even_length (a : Core s 0) : ∃ w, Move s w ∧ Safe w := by
  obtain ⟨x,hx,H⟩ := s.toFinset.exists_max_image id ⟨1,mem_toFinset.mpr a.1⟩
  have mem := mem_toFinset.mp hx
  have top : ∀ y ∈ s, y≤x := fun y my => H y (mem_toFinset.mpr my)
  have odd := a.2.1 x mem
  have big := card_pos_iff_exists_mem.mpr ⟨1,a.1⟩
  have even := a.2.2
  have len : (s.erase x).card%2=1 := by rw [card_erase_of_mem mem,Nat.pred_eq_sub_one];omega
  have rest : 1∈s.erase x := by
    by_cases eq : 1=x
    · obtain ⟨y,hy⟩ := card_pos_iff_exists_mem.mp (show 0<(s.erase x).card by omega)
      have ay := mem_of_mem_erase hy
      have := a.2.1 y ay
      have := top y ay
      rw [show 1=y by omega]
      exact hy
    exact (mem_erase_of_ne eq).mpr a.1
  have core : Core (s.erase x) 1 :=
    ⟨rest,fun z hz => a.2.1 z (mem_of_mem_erase hz),len⟩
  by_cases dup : x∈s.erase x
  · have sel : x ::ₘ x ::ₘ 0 ≤ s := by
      change x ::ₘ ({x} : Pos) ≤ s
      simpa only [cons_erase mem] using cons_le_cons x (singleton_le.mpr dup)
    exact ⟨s.erase x,⟨x,x,sel,by omega,le_rfl,by simp⟩,Or.inl core⟩
  have small : ∀ y ∈ s.erase x, y<x-1 := by
    intro y hy
    have ay := mem_of_mem_erase hy
    have oy := a.2.1 y ay
    have := top y ay
    have ne : y≠x := fun eq => dup (eq ▸ hy)
    omega
  have pos := small _ rest
  have op := cut (show 1<x by omega) rest
  rw [cons_erase mem] at op
  exact ⟨_,op,Or.inr ⟨x-1,_,rfl,core,by omega,small⟩⟩

private theorem answer (A : Safe s) (m : Move s t) : ∃ w, Move t w ∧ Safe w := by
  rcases A with A | ⟨e,u,rfl,B,even,large⟩
  · obtain ⟨c,C,_,rfl|⟨d,rfl,pos,de,_⟩⟩ := move_core A m
    · exact from_even_length C
    exact ⟨_,cut pos C.1,Or.inl (add_odd C (by omega))⟩
  obtain ⟨a,b,sel,hb,le,rfl⟩ := m
  by_cases eq : a=e
  · subst a
    have keep : b∈u := singleton_le.mp ((cons_le_cons_iff _).mp sel)
    have lt := large _ keep
    have ob := B.2.1 b keep
    rw [if_neg lt.ne',erase_cons_head]
    apply from_even_length
    refine ⟨mem_cons.mpr (Or.inr B.1),?_,by rw [card_cons];have := B.2.2;omega⟩
    intro z hz
    rcases mem_cons.mp hz with rfl|h
    · omega
    exact B.2.1 z h
  have ma : a∈u := (mem_cons.mp (mem_of_le sel (by simp) : a∈e ::ₘ u)).resolve_left eq
  have lt := large _ ma
  have inner : a ::ₘ b ::ₘ 0 ≤ u :=
    (le_cons_of_notMem (show e∉a ::ₘ b ::ₘ (0 : Pos) by simp [lt.ne',show e≠b by omega])).mp sel
  let v := if a=b then u.erase a else (a-b) ::ₘ u.erase a
  have mv : Move u v := ⟨a,b,inner,hb,le,rfl⟩
  have same : (if a=b then (e ::ₘ u).erase a else (a-b) ::ₘ (e ::ₘ u).erase a) =
      e ::ₘ v := by
    rw [erase_cons_tail u lt.ne']
    unfold v
    split
    · rfl
    exact cons_swap _ _ _
  rw [same]
  obtain ⟨c,C,sub,V|⟨d,V,pos,de,x,hx,dx⟩⟩ := move_core B mv
  · rw [V]
    have pe := large 1 B.1
    exact ⟨_,cut pe C.1,Or.inl (add_odd C (by omega))⟩
  rw [V,cons_swap e d]
  have cutd := cut pos (mem_cons.mpr (Or.inr C.1) : 1∈e ::ₘ c)
  rw [cons_swap (d-1) e] at cutd
  refine ⟨_,cutd,Or.inr ⟨e,_,rfl,add_odd C (by omega),even,?_⟩⟩
  intro y hy
  rcases mem_cons.mp hy with rfl|h
  · have := large x hx
    omega
  exact large _ (mem_of_le sub h)

/-- Ho2ru's A and B classes are losing, for all multiset sizes. -/
theorem loses (law : IsPSet L) (s : Pos) (h : Safe s) : s ∈ L := by
  induction s using WellFounded.induction (measure (fun x : Pos => x.sum)).wf with
  | h s ih =>
    apply (law s).mpr
    intro t m bad
    obtain ⟨w,n,W⟩ := answer h m
    exact (law t).mp bad w n (ih w (lt_trans (decreases n) (decreases m)) W)

theorem odd_iff (law : IsPSet L) (one : 1∈s) (odd : ∀ a∈s, a%2=1) :
    s∈L ↔ s.card%2=1 := by
  refine ⟨?_,fun h => loses law _ (Or.inl ⟨one,odd,h⟩)⟩
  intro good
  by_contra bad
  obtain ⟨w,m,W⟩ := from_even_length (s:=s) ⟨one,odd,by omega⟩
  exact (law _).mp good w m (loses law _ W)

theorem largest_even (law : IsPSet L) (a : Core s 1) {e : ℕ}
    (even : e%2=0) (large : ∀ x ∈ s, x<e) : e ::ₘ s ∈ L :=
  loses law _ (Or.inr ⟨_,_,rfl,a,even,large⟩)

theorem odd_three {a b : ℕ} (h : a%2=1 ∧ b%2=1) : Strategy.Loses [b,a,1] := by
  intro L law
  apply loses law
  left
  change Core (b ::ₘ a ::ₘ 1 ::ₘ 0) 1
  simp [Core,h.1,h.2]

theorem even_four {a b c : ℕ} (h : a%2=1 ∧ b%2=1 ∧ c%2=0 ∧ a<c ∧ b<c) :
    Strategy.Loses [c,b,a,1] := by
  obtain ⟨ha,hb,hc,u,v⟩ := h
  intro L law
  apply largest_even law (s:=b ::ₘ a ::ₘ 1 ::ₘ 0) _ hc
  · simp [u,v,show 1<c by omega]
  · simp [Core,ha,hb]

#print axioms loses
#print axioms odd_iff
#print axioms largest_even
end BCert.Anchor
