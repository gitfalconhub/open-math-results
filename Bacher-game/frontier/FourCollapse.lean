import FourSeed

namespace BCert.FourTail

open Multiset PairWindow
variable {L : Set BCert.Pos} {S : Set ℕ} {b n d r : ℕ} {V : ℕ → Prop}

private theorem offsets (n b r : ℕ) (odd : b%2=1) :
    n%8=r%8 ∨ n%8=(r+b)%8 ∨ n%8=(r+2*b)%8 ∨ n%8=(r+3*b)%8 ∨
    n%8=(r+4*b)%8 ∨ n%8=(r+5*b)%8 ∨ n%8=(r+6*b)%8 ∨ n%8=(r+7*b)%8 := by
  have h : (n+8-r%8)%8 < 8 := Nat.mod_lt _ (by decide)
  have e : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
  rcases e with e | e | e | e <;> omega

theorem Mask.support (mask : Mask V b r) (odd : b%2=1) :
    ∃ m, ∀ n ≥ m, V n → n%8=r%8 ∨ n%8=(r+2*b)%8 ∨ n%8=(r+5*b)%8 := by
  obtain ⟨i,hi⟩ := mask.h1
  obtain ⟨j,hj⟩ := mask.h3
  obtain ⟨k,hk⟩ := mask.h4
  obtain ⟨l,hl⟩ := mask.h6
  obtain ⟨u,hu⟩ := mask.h7
  refine ⟨i+j+k+l+u,fun n hn v => ?_⟩
  rcases offsets n b r odd with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact ((hi _ (by omega) h).mp v).elim
  · exact .inr (.inl h)
  · exact ((hj _ (by omega) h).mp v).elim
  · exact ((hk _ (by omega) h).mp v).elim
  · exact .inr (.inr h)
  · exact ((hl _ (by omega) h).mp v).elim
  · exact ((hu _ (by omega) h).mp v).elim

theorem good_pair (law : BCert.IsPSet L) (good : Good S) (h4 : 4∈S)
    (hn : n∈S) (ne : n≠4) (pos : 0<n) : n%8<4 := by
  have H := good L law {4,n} (by simp) (by
    intro w hw
    change w ∈ ({4,n} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simpa using ne.symm),Finset.singleton_val] at H
  exact (pair_four law pos).mp H

/-- An odd witness determines a single possible odd residue in the tail. -/
theorem witness (good : Good S) (h4 : 4∈S) (hb : b∈S) (odd : b%2=1) :
    ∃ r m, r%2=0 ∧ ∀ n ≥ m, n∈S →
      n%8=r%8 ∨ n%8=(r+2*b)%8 ∨ n%8=(r+5*b)%8 := by
  obtain ⟨L,law⟩ := BCert.exists_game
  have p := good_pair law good h4 hb (by omega) (by omega)
  obtain ⟨r,hr,mask⟩ := shape law odd
  obtain ⟨m,cover⟩ := mask.support odd
  refine ⟨r,m+b+5,by omega,fun n hn hm => cover n (by omega) ?_⟩
  have tri := good L law {n,b,4} (by simp) (by
    intro z hz
    change z ∈ ({n,b,4} : Finset ℕ) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.insert_val_of_notMem (by simp;omega),
    Finset.singleton_val] at tri
  exact tri

theorem collapse (good : Good S) (h4 : 4∈S) :
    ∃ r m, (r=0 ∨ r=1 ∨ r=3) ∧ ∀ n ≥ m, n∈S → n%8=r := by
  obtain ⟨j,hj⟩ := Two.anchor good (by decide : 0<4) h4
  have even (n : ℕ) (hn : j ≤ n) (hm : n∈S) (he : n%2=0) : n%8=0 := by
    have t := (hj n hn hm).mp (by omega)
    omega
  by_cases ub : ∀ k, ∃ n ≥ k, n∈S ∧ n%2=1
  · obtain ⟨b,_,hb,ob⟩ := ub 0
    obtain ⟨r,m,er,u⟩ := witness good h4 hb ob
    obtain ⟨c,hc,cm,oc⟩ := ub m
    have eq (n : ℕ) (hn : m≤n) (nm : n∈S) (on' : n%2=1) : n%8=c%8 := by
      have h := u c hc cm
      have e := u n hn nm
      omega
    obtain ⟨s,l,es,v⟩ := witness good h4 cm oc
    obtain ⟨x,hx,xm,ox⟩ := ub (m+l)
    have sx := v x (by omega) xm
    have ex := eq x (by omega) xm ox
    have sr : s%8=4 := by omega
    obtain ⟨L,law⟩ := BCert.exists_game
    have pc := good_pair law good h4 cm (by omega) (by omega)
    refine ⟨c%8,m+l+j,by omega,fun n hn nm => ?_⟩
    by_cases ne : n%2=0
    · have h := even n (by omega) nm ne
      have y := v n (by omega) nm
      omega
    · exact eq n (by omega) nm (by omega)
  · push Not at ub
    obtain ⟨k,hk⟩ := ub
    exact ⟨0,j+k, .inl rfl,fun n hn nm =>
      even n (by omega) nm (by have := hk n (by omega) nm;omega)⟩

/-- At any positive scale d, the normalized multiples of d in a good set
    containing 4d eventually occupy just one of the classes 0, 1, 3 modulo 8. -/
theorem scaled (good : Good S) (hd : 0<d) (h4 : d*4 ∈ S) :
    ∃ r m, (r=0 ∨ r=1 ∨ r=3) ∧ ∀ n ≥ m, d*n ∈ S → n%8=r :=
  collapse (S := {x | d*x ∈ S}) (pull good hd) h4

#print axioms shape
#print axioms witness
#print axioms collapse
#print axioms scaled

end BCert.FourTail
