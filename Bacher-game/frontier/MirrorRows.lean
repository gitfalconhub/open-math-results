import UnitRows

/-!
If two simultaneous additions fail, every reduced odd progression
contains an entire reduced subprogression with no reflected hits,
simultaneously at any prescribed finite set of scales.
-/
namespace BCert.Row12.UnitRows
open Progression
open PairWindow (pair)
variable {L : Set Pos} {d k r : ℕ} {s : Course} {A : ℕ → Prop}

/-- Only two four-pile questions are used. No pair test appears. -/
def Mirror (L : Set Pos) (d k : ℕ) : Prop :=
  ∃ r, 0<r ∧ r<k ∧ r%2=1 ∧ r.Coprime k ∧
    Probe L d k r ∧ Probe L d k (2*k-r)

private theorem otherUnit (rk : r<k) (h : r.Coprime k) :
    (2*k-r).Coprime k := by
  let c:=Nat.gcd (2*k-r) k
  have left : c ∣ 2*k-r := Nat.gcd_dvd_left _ _
  have right : c ∣ k := Nat.gcd_dvd_right _ _
  have dr : c ∣ r := by
    have t := Nat.dvd_sub (dvd_mul_of_dvd_right right 2) left
    rwa [show 2*k-(2*k-r)=r by omega] at t
  have go := Nat.dvd_gcd dr right
  rw [show Nat.gcd r k=1 from h] at go
  exact Nat.dvd_one.mp go

theorem hit_of_mirror (law : IsPSet L) (h : Mirror L d k) : Hit L d k := by
  obtain ⟨r,pr,rk,ro,u,left,right⟩ := h
  by_cases pos : pair k r ∈ L
  · exact ⟨r,pr,ro,u,pos,left⟩
  exact ⟨2*k-r,by omega,by omega,otherUnit rk u,(reflected law pr rk).mpr pos,right⟩

/-- It is enough to have hits in every refinement of one class. -/
theorem fromMirror (law : IsPSet L) (pd : 0<d)
    (h : ∀ t : Course, t.finer s → ∃ k, t.has k ∧ A k ∧ Mirror L d k) :
    Ladder A s d := by
  apply build law pd
  intro t sub
  obtain ⟨k,hk,a,ok⟩ := h t sub
  exact ⟨k,hk,a,hit_of_mirror law ok⟩

/-- Direct sufficient condition at the fixed scale one. -/
theorem eventuallyMirror (law : IsPSet L) (B : ℕ)
    (h : ∀ k, B<k → k%2=1 → Mirror L 1 k) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, B < f i ∧ f i%2=1) ∧
      ∀ i j, i<j → (f j).Coprime (f i) ∧
        Good (members [4*f j,4*f i,2,1]) := by
  let start : Course := ⟨1,1,B,by decide,by decide,by decide⟩
  have hh : Ladder (fun _ => True) start 1 := by
    apply fromMirror law (by decide)
    intro t st
    obtain ⟨k,b,hk⟩ := t.above B
    exact ⟨k,hk,trivial,h k b hk.2.1⟩
  obtain ⟨f,inc,all,good⟩ := hh
  refine ⟨f,inc,fun i => ⟨(all i).1.1,(all i).1.2.1⟩,?_⟩
  intro i j hij
  simpa only [Nat.one_mul] using good i j hij

/-- Avoid all hits in an entire reduced progression, without shifting
    or rescaling the given finite collection of positive scales. -/
theorem commonMiss (law : IsPSet L) (s : Course) (A : ℕ → Prop) (D : Finset ℕ)
    (pos : ∀ d∈D, 0<d) (none : ∀ d∈D, ¬Ladder A s d) :
    ∃ t : Course, t.finer s ∧ ∀ d∈D, ∀ k, t.has k → A k → ¬Hit L d k := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨s,Course.self s,by simp⟩
  | @insert d D _ ih =>
    obtain ⟨t,ts,old⟩ := ih
      (fun i hi => pos i (Finset.mem_insert_of_mem hi))
      (fun i hi => none i (Finset.mem_insert_of_mem hi))
    have ex : ∃ u : Course, u.finer t ∧ ∀ k, u.has k → A k → ¬Hit L d k := by
      by_contra bad
      have supply : ∀ u : Course, u.finer t → ∃ k, u.has k ∧ A k ∧ Hit L d k := by
        intro u sub
        by_contra miss
        exact bad ⟨u,sub,fun k hk a x => miss ⟨k,hk,a,x⟩⟩
      obtain ⟨f,inc,all,good⟩ := build law (pos d (Finset.mem_insert_self _ _)) supply
      exact none d (Finset.mem_insert_self _ _)
        ⟨f,inc,fun i => ⟨Course.inheritIndex ts (all i).1,(all i).2⟩,good⟩
    obtain ⟨u,ut,miss⟩ := ex
    refine ⟨u,Course.trans ts ut,?_⟩
    intro j hj k hk a
    rcases Finset.mem_insert.mp hj with eq|hd
    · subst j
      exact miss k hk a
    exact old j hd k (Course.inheritIndex ut hk) a

theorem fixedScales (law : IsPSet L) (s : Course) (D : Finset ℕ)
    (pos : ∀ d∈D, 0<d) (none : ¬Family) :
    ∃ t : Course, t.finer s ∧ ∀ d∈D, ∀ k, t.has k → ¬Mirror L d k := by
  obtain ⟨t,ts,miss⟩ := commonMiss law s (fun _ => True) D pos
    (fun d hd x => none (Ladder.family (pos d hd) x))
  exact ⟨t,ts,fun d hd k hk mir => miss d hd k hk trivial (hit_of_mirror law mir)⟩

/-- The witnessing scale may change between tests. A single scale
    still supplies the infinite sequence in the conclusion. -/
theorem pickScale (law : IsPSet L) (s : Course) (A : ℕ → Prop) (D : Finset ℕ)
    (pos : ∀ d∈D, 0<d)
    (h : ∀ t : Course, t.finer s → ∃ d∈D, ∃ k, t.has k ∧ A k ∧ Mirror L d k) :
    ∃ d ∈ D, Ladder A s d := by
  by_contra no
  obtain ⟨t,ts,miss⟩ := commonMiss law s A D pos (fun d hd x => no ⟨d,hd,x⟩)
  obtain ⟨d,hd,k,hk,a,m⟩ := h t ts
  exact miss d hd k hk a (hit_of_mirror law m)

#print axioms hit_of_mirror
#print axioms fromMirror
#print axioms eventuallyMirror
#print axioms commonMiss
#print axioms fixedScales
#print axioms pickScale
end BCert.Row12.UnitRows
