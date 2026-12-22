import JointData
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/- The finite graph and the corresponding family of concrete sets. -/
namespace BCert.Seventy
open Packed

def labels : Finset ℕ := (Finset.range 70).image (fun i => i+1)
def anchors : Finset ℕ := {24,4,3}
def oneMore (i : ℕ) := insert (48*i) anchors
def twoMore (p : ℕ × ℕ) := insert (48*p.2) (oneMore p.1)

def catalog : Finset (Finset ℕ) :=
  insert anchors ((labels.image oneMore) ∪ (pairs.toFinset.image twoMore))

def terminals : Finset (Finset ℕ) :=
  (isolated.toFinset.image oneMore) ∪ (pairs.toFinset.image twoMore)

def triangles : Bool :=
  scan (fun k => scan (fun j =>
    if (j,k) ∈ pairs then scan (fun i =>
      decide ((i,j) ∈ pairs → (i,k) ∈ pairs →
        i=1 ∧ ((j,k) ∈ blockA ∨ (j,k) ∈ blockB))) (j-1)
    else true) (k-1)) 70

set_option maxHeartbeats 0

theorem sizes : catalog.card = 163 ∧ terminals.card = 104 ∧
    (catalog.filter fun s => s.card=5).card = 92 ∧
    (terminals.filter fun s => s.card=4).card = 12 ∧
    (∀ s ∈ catalog, s.card ≤ 5) ∧
    terminals = catalog.filter (fun s => ∀ t ∈ catalog, s ⊆ t → t=s) := by
  native_decide

theorem edgeData : pairs.Nodup ∧ pairs.length = 92 ∧
    (∀ p ∈ pairs, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 70) ∧
    triangles = true := by native_decide

theorem triangle {i j k : ℕ} (pi : 0 < i) (ij : i < j) (jk : j < k) (hk : k ≤ 70)
    (a : (i,j) ∈ pairs) (b : (i,k) ∈ pairs) (c : (j,k) ∈ pairs) :
    i=1 ∧ ((j,k) ∈ blockA ∨ (j,k) ∈ blockB) := by
  have t := edgeData.2.2.2
  unfold triangles at t
  have t1 := scan_ok t (by omega : 0 < k) hk
  have t2 := scan_ok t1 (by omega : 0 < j) (by omega)
  rw [if_pos c] at t2
  exact of_decide_eq_true (scan_ok t2 pi (by omega)) a b

theorem label_iff {i : ℕ} : i ∈ labels ↔ 0 < i ∧ i ≤ 70 := by
  simp only [labels,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,h,e⟩;omega
  intro h
  exact ⟨i-1,by omega,by omega⟩

#print axioms sizes
#print axioms edgeData
#print axioms triangle
end BCert.Seventy
