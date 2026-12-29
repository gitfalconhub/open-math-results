import PinSwap

/-! A purely arithmetic trigger for a paid pair of drops. No
divisibility by the small site numbers is required. -/
namespace BCert.Row12.Falling
open Progression UnitRows Early BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {n k r u : ℕ}

def evenMark (k r : ℕ) :=
  0<r ∧ r<k ∧ r.Coprime k ∧ ∃ a, a%2=0 ∧ 0<a ∧ a<k ∧ a*r ≡ 1 [MOD k]

structure Packet (u n : ℕ) : Prop where
  size : 2≤n
  odd : n%2=1
  upper : u%2=1
  small : (2*(2*n-2)+20)^2 ≤ 2*(2*u+1+1)
  gate : u/n%2=1
  middle : evenMark u n
  outside : ∀ j, j<4 → evenMark (2*u+1) (2*n-2+j)

theorem evenMark.read (law : IsPSet L) (odd : k%2=1) (h : evenMark k r) :
    Marked L k r := by
  obtain ⟨p,g,y,a,e,t,l,w⟩ := h
  exact Ends.certified law odd p g y e t l w

theorem Packet.target (law : IsPSet L) (outer : ¬Hit L 1 (2*u+1)) (h : Packet u n) :
    repeated (Travel.sample L (2*u+1) (horizon (2*u+1))) (2*n-2) 2 := by
  have lo := h.size
  have hi := h.middle.2.1
  have term (i : ℕ) (h0 : i<4) :
      Travel.sample L (2*u+1) (horizon (2*u+1)) (2*n-2+i) ↔ (2*n-2+i)%2=0 :=
    (quick law (by omega) (by omega)).trans
      (prescribed_at law (by omega) outer ((h.outside i h0).read law (by omega)))
  intro i hi'
  exact ⟨(term (2*i) (by omega)).mpr (by omega),by
    rw [Nat.add_assoc]
    intro on
    have := (term (2*i+1) (by omega)).mp on
    omega⟩

theorem Packet.force (law : IsPSet L) (outer : ¬Hit L 1 (2*u+1)) (inner : ¬Hit L 2 n)
    (h : Packet u n) : ∃ b, placed L (2*u+1) (2*n-2) b := by
  have pin := swapped_pin law h.size h.odd h.upper h.small inner
    (h.middle.read law h.upper) h.gate
  exact mixed_band law (by have := h.size;omega) h.small pin (h.target law outer)

def charged (L : Set Pos) (u : ℕ) (s : Finset ℕ) :=
  ∃ f : {n // n ∈ s} → ℕ, Function.Injective f ∧
    ∀ i, placed L (2*u+1) (2*i.val-2) (f i) ∧ live L (2*u+1) (f i)

theorem pay_all (law : IsPSet L) (outer : ¬Hit L 1 (2*u+1))
    (s : Finset ℕ) (inner : ∀ n ∈ s, ¬Hit L 2 n) (h : ∀ n ∈ s, Packet u n) :
    charged L u s := by
  have all (i : {n // n ∈ s}) := (h i.1 i.2).force law outer (inner i.1 i.2)
  let f := fun i => Classical.choose (all i)
  have q (i : {n // n ∈ s}) : placed L (2*u+1) (2*i.val-2) (f i) :=
    Classical.choose_spec (all i)
  refine ⟨f,?_,fun i => ⟨q i,(q i).real⟩⟩
  intro i j eq
  have x := (h i.1 i.2).odd
  have y := (h j.1 j.2).odd
  have p := (h i.1 i.2).size
  have e := (h j.1 j.2).size
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact ((q i).separated (q j) (by omega) eq).elim
  · exact Subtype.ext a
  exact ((q j).separated (q i) (by omega) eq.symm).elim

/-- Choose the progression once, before specifying the row or packet list. -/
theorem packet_course (law : IsPSet L) (none : ¬Family) (c : Course) :
    ∃ t : Course, t.finer c ∧ ∀ u, t.has (2*u+1) → ∀ s : Finset ℕ,
      (∀ n ∈ s, t.has n ∧ Packet u n) → charged L u s := by
  have pos : ∀ d ∈ ({1,2} : Finset ℕ), 0<d := by simp
  obtain ⟨t,sub,h⟩ := commonMiss law c (fun _ => True) {1,2} pos
    (fun d hd x => none (Ladder.family (pos d hd) x))
  refine ⟨t,sub,?_⟩
  intro u hu s hs
  exact pay_all law (h 1 (by simp) _ hu trivial) s
    (fun n hn => h 2 (by simp) n (hs n hn).1 trivial) (fun n hn => (hs n hn).2)

#print axioms evenMark.read
#print axioms Packet.target
#print axioms Packet.force
#print axioms pay_all
#print axioms packet_course
end BCert.Row12.Falling
