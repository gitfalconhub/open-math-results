import DropPermit
import DropProjected

/-!
Each spatial position has its own latest transition at which a drop
cannot persist. Only a fresh drop at that transition or at a later
one can reach the terminal word. This cutoff uses only the preceding
physical row. One can choose a still later recovery when the actual
word loses the drop after the cutoff.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Crossing
open BCert.Second.Gap (odd)
open BCert.Second.Falling (permit persist westDoor permits origin)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v : ℕ}

def allowedAt (L : Set Pos) (k j r : ℕ) :=
  permit (field L) (2*k) (mid k j r)

def lastingAt (L : Set Pos) (k j r : ℕ) :=
  persist (field L) (2*k) (mid k j r)

/-- The index v identifies the projected site paying for r. -/
def issued (L : Set Pos) (k j r v : ℕ) :=
  let y := mid k j r
  (v=r ∧ mark L k j r) ∨
    (¬mark L k j r ∧ ¬E L (2*k-1) (y+2) ∧
      odd (field L) (2*k) y ∧ ¬E L (2*k-1) (y-1) ∧
      ((v=r ∧ E L (2*k-1) y) ∨
       (v+1=r ∧ ¬E L (2*k-1) y ∧ westDoor (field L) (2*k) y)))

theorem issued_key (f : issued L k j r v) :
    key L k j v ∧ v ≤ r ∧ r ≤ v+1 := by
  rcases f with ⟨e,m⟩|⟨_,_,z,_,⟨e,p⟩|⟨e,_,w⟩⟩
  · subst v
    exact ⟨from_mark m,le_rfl,by omega⟩
  · subst v
    exact ⟨.inl p,le_rfl,by omega⟩
  subst r
  have eq := step_mid k j v
  unfold BCert.Second.Gap.odd at z
  unfold westDoor at w
  rw [eq,Nat.add_sub_cancel,show mid k j v+2-3=mid k j v-1 by omega] at w
  rw [eq,show mid k j v+2-1=mid k j v+1 by omega] at z
  exact ⟨.inr (.inr ⟨z,w.2⟩),by omega,le_rfl⟩

theorem necessary (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k)
    (h : edge (Travel.sample L k (j+1)) r) :
    allowedAt L k j r ∧ (Travel.sample L k j r → lastingAt L k j r) := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1≤r+1) fit
  rw [step_mid] at b'
  simp only [edge,←out_eq L k j,step_mid] at h
  rw [←old_eq L k j]
  exact permits (secondLaws law) (Powers.dRule law) b b' (left_gate hr (by omega)) h.1 h.2

theorem issue (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k)
    (h : edge (Travel.sample L k (j+1)) r)
    (f : ¬edge (Travel.sample L k j) r) : ∃ v, issued L k j r v := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1≤r+1) fit
  rw [step_mid] at b'
  simp only [edge,←out_eq L k j,step_mid] at h
  simp only [edge,←old_eq L k j,step_mid] at f
  have p := origin (secondLaws law) (Powers.dRule law) (by omega) b b'
    (left_gate hr (by omega)) h.1 h.2 f
  by_cases hot : mark L k j r
  · exact ⟨r,.inl ⟨rfl,hot⟩⟩
  obtain ⟨q,w,u⟩ := p.resolve_left hot
  have midOn := (BCert.Second.Falling.force (secondLaws law)
    (Powers.dRule law) (by omega) b b' h.1 h.2 hot).1
  have := b'.room
  have neg := (((secondLaws law).e (by omega) (by omega)).mp midOn).1
  by_cases yes : E L (2*k-1) (mid k j r)
  · exact ⟨r,.inr ⟨hot,neg,q,w,.inl ⟨rfl,yes⟩⟩⟩
  exact ⟨r-1,.inr ⟨hot,neg,q,w,.inr ⟨by omega,yes,u.resolve_left yes⟩⟩⟩

open Finset

noncomputable def barriers (L : Set Pos) (k t u r : ℕ) :=
  insert t (((Ico t u).filter (fun j => ¬lastingAt L k j r)).image (fun j => j+1))

noncomputable def cut (L : Set Pos) (k t u r : ℕ) :=
  (barriers L k t u r).max' ⟨t,mem_insert_self _ _⟩

theorem cut_start (L : Set Pos) (k t u r : ℕ) : t ≤ cut L k t u r :=
  le_max' _ _ (mem_insert_self _ _)

theorem cut_end (L : Set Pos) (k t u r : ℕ) :
    cut L k t u r = t ∨
      (t < cut L k t u r ∧ cut L k t u r ≤ u ∧ ¬lastingAt L k (cut L k t u r-1) r) := by
  have h : cut L k t u r ∈ barriers L k t u r := max'_mem _ _
  rcases mem_insert.mp h with eq | e
  · exact .inl eq
  obtain ⟨j,d,eq⟩ := mem_image.mp e
  obtain ⟨b,stop⟩ := mem_filter.mp d
  have z := mem_Ico.mp b
  right
  rw [←eq,Nat.add_sub_cancel]
  exact ⟨by omega,by omega,stop⟩

theorem cut_iff (hs : t ≤ s) : cut L k t u r ≤ s ↔
    ∀ j, s ≤ j → j < u → lastingAt L k j r := by
  constructor
  · intro low j f g
    apply Classical.byContradiction
    intro off
    have b : j+1 ∈ barriers L k t u r :=
      mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,g⟩,off⟩,rfl⟩)
    have z : j+1 ≤ cut L k t u r := le_max' _ _ b
    omega
  intro clear
  rcases cut_end L k t u r with h|⟨_,up,off⟩
  · omega
  by_contra late
  exact off (clear _ (by omega) (by omega))

/-- A proposed recovery at j produces a drop at j+1, so comparison
is with j+1, allowing recovery at the last incompatible transition. -/
def recovers (L : Set Pos) (k t u r j v : ℕ) :=
  t ≤ j ∧ j < u ∧ cut L k t u r ≤ j+1 ∧ allowedAt L k j r ∧ issued L k j r v

def survivor (L : Set Pos) (k t u r : ℕ) :=
  edge (Travel.sample L k t) r ∧ cut L k t u r=t

theorem classify (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (hr : 1 ≤ r) (fit : r+1 < k)
    (h : edge (Travel.sample L k u) r) :
    (survivor L k t u r ∧ ∀ s, t ≤ s → s ≤ u → edge (Travel.sample L k s) r) ∨
    ∃ j v, recovers L k t u r j v ∧ ¬edge (Travel.sample L k j) r ∧
      ∀ s, j < s → s ≤ u → edge (Travel.sample L k s) r := by
  have follow (s : ℕ) (hs : t ≤ s)
      (g : ∀ j, s ≤ j → j ≤ u → edge (Travel.sample L k j) r) : cut L k t u r ≤ s := by
    apply (cut_iff hs).mpr
    intro j lo up
    exact (necessary law hk (by omega : 1≤j) hr fit (g (j+1) (by omega) (by omega))).2
      (g j lo (by omega)).1
  have back (j : ℕ) (low : t ≤ j) (on : edge (Travel.sample L k (j+1)) r)
      (no : ¬∃ v, issued L k j r v) : edge (Travel.sample L k j) r :=
    Classical.byContradiction (fun miss => no (issue law hk (Nat.le_trans ht low) hr fit on miss))
  rcases last_change (w:=fun s => edge (Travel.sample L k s) r)
    (c:=fun j => ∃ v, issued L k j r v) le back h with all|⟨j,lo,up,fee,miss,tail⟩
  · exact .inl ⟨⟨all t le_rfl le,Nat.le_antisymm (follow t le_rfl all)
      (cut_start L k t u r)⟩,all⟩
  obtain ⟨v,key⟩ := fee
  have yes := (necessary law hk (Nat.le_trans ht lo) hr fit (tail (j+1) (Nat.lt_succ_self j) up)).1
  exact .inr ⟨j,v,⟨lo,up,follow (j+1) (by omega) tail,yes,key⟩,miss,tail⟩

#print axioms issued_key
#print axioms necessary
#print axioms issue
#print axioms cut_end
#print axioms cut_iff
#print axioms classify
end BCert.Row12.Falling
