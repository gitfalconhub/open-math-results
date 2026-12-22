import RayLeast
import Reflect

/- Exact least eventual period for the individual admission test of the
   good seed {14,19}. There is no joint extension claim. -/
namespace BCert.EvenRay
open Multiset
open PairWindow (pair pair_same)

variable {L : Set Pos} {n : ℕ}

private theorem single (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

theorem seed1419 : Good (members [19,14]) := by
  obtain ⟨L,law⟩ := exists_game
  have empty : Good (members []) := by
    intro _ _ U ne sub
    obtain ⟨z,hz⟩ := ne
    exact False.elim (List.not_mem_nil (sub hz))
  rw [extension_tests law [14] (by simp) (by simp),extension_tests law [] (by simp) (by simp),
    List.sublists_nil,List.sublists_singleton]
  simp only [List.forall_mem_cons]
  exact ⟨⟨empty,single law 14,by simp⟩,single law 19,pair19 law,by simp⟩

theorem admission1419 (law : IsPSet L) (high : 19<n) :
    Good (members [n,19,14]) ↔
      pair n 19 ∈ L ∧ pair n 14 ∈ L ∧ triple L 14 19 n := by
  rw [extension_tests law [19,14] (by decide) (by simp;omega),
    show [19,14].sublists=[[],[19],[14],[19,14]] from rfl]
  simp only [List.forall_mem_cons]
  exact ⟨fun h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,
          fun h => ⟨seed1419,single law n,h.1,h.2.1,h.2.2,by simp⟩⟩

theorem full_clock (hn : 398≤n) :
    Good (members [n+21280,19,14]) ↔ Good (members [n,19,14]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [admission1419 law (by omega : 19<n+21280), admission1419 law (by omega : 19<n),
    pair_same law (by decide : 0<19) (by omega : 0<n+21280) (by omega : 0<n)
      (by unfold Nat.ModEq; omega),
    pair_same law (by decide : 0<14) (by omega : 0<n+21280) (by omega : 0<n)
      (by unfold Nat.ModEq; omega),
    fourteen_nineteen law (by omega : 0<n+21280), fourteen_nineteen law (by omega : 0<n)]
  unfold mark1419
  rw [if_neg (by omega), if_neg (by omega), show (n+21280)%160=n%160 by omega]

private theorem prim {u v : ℕ} (g : u.Coprime v) : PairWindow.primitive u v := by
  intro c d e
  have h := Nat.dvd_gcd d e
  rw [g.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

private theorem pair_tests (law : IsPSet L) :
    pair 20 14 ∈ L ∧ pair 32 19 ∈ L ∧ pair 8 14 ∉ L ∧ pair 12 19 ∉ L := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,b,h,k,d,e⟩ := PairWindow.certificate law 2 (by decide) 10 7
      (by decide) (by decide) (prim (by decide))
    apply e.mpr
    simp [PairWindow.flag]
    omega
  · obtain ⟨a,b,h,k,d,e⟩ := PairWindow.certificate law 1 (by decide) 32 19
      (by decide) (by decide) (prim (by decide))
    apply e.mpr
    simp [PairWindow.flag]
    omega
  · obtain ⟨a,b,h,k,d,e⟩ := PairWindow.certificate law 2 (by decide) 4 7
      (by decide) (by decide) (prim (by decide))
    intro y
    have z := e.mp y
    simp [PairWindow.flag] at z
    omega
  · obtain ⟨a,b,h,k,d,e⟩ := PairWindow.certificate law 1 (by decide) 12 19
      (by decide) (by decide) (prim (by decide))
    intro y
    have z := e.mp y
    simp [PairWindow.flag] at z
    omega

theorem good412 : Good (members [412,19,14]) := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨a,b,_⟩ := pair_tests law
  refine (admission1419 law (by decide : 19<412)).mpr ⟨?_,?_,?_⟩
  · exact (pair_same law (by decide : 0<19) (by decide : 0<412)
      (by decide : 0<32) (by decide)).mpr b
  · exact (pair_same law (by decide : 0<14) (by decide : 0<412)
      (by decide : 0<20) (by decide)).mpr a
  · exact (fourteen_nineteen law (by decide : 0<412)).mpr (by decide)

private theorem rejects (q : ℕ) (pq : q.Prime) (dq : q ∣ 21280) :
    ¬Good (members [412+21280/q,19,14]) := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨_,_,c,d⟩ := pair_tests law
  rw [show 21280=2^5*5*7*19 by decide,pq.dvd_mul,pq.dvd_mul,pq.dvd_mul] at dq
  have cases : q=2 ∨ q=5 ∨ q=7 ∨ q=19 := by
    rcases dq with ((h|h)|h)|h
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
        (pq.dvd_of_dvd_pow h)).resolve_left pq.ne_one)
    · exact Or.inr (Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left pq.ne_one))
    · exact Or.inr (Or.inr (Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left pq.ne_one)))
    · exact Or.inr (Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 19)).mp h).resolve_left pq.ne_one)))
  rw [admission1419 law (Nat.lt_of_lt_of_le (by decide : 19<412) (Nat.le_add_right 412 (21280/q))),
    fourteen_nineteen law (Nat.lt_of_lt_of_le (by decide : 0<412) (Nat.le_add_right 412 (21280/q)))]
  rintro ⟨x,y,t⟩
  rcases cases with rfl|rfl|rfl|rfl
  · exact (by decide : mark1419 (412+21280/2) ≠ true) t
  · exact (by decide : mark1419 (412+21280/5) ≠ true) t
  · exact c ((pair_same law (by decide : 0<14) (by decide : 0<412+21280/7)
      (by decide : 0<8) (by decide)).mp y)
  · exact d ((pair_same law (by decide : 0<19) (by decide : 0<412+21280/19)
      (by decide : 0<12) (by decide)).mp x)

theorem least_full (p : ℕ) :
    (∃ N, ∀ n≥N, Good (members [n+p,19,14]) ↔ Good (members [n,19,14])) ↔ 21280 ∣ p :=
  least_clock (f:=fun x => Good (members [x,19,14])) (s:=398) (t:=21280) (j:=412)
    (by decide) (fun _ h => full_clock h) (by decide) good412 rejects p

#print axioms seed1419
#print axioms admission1419
#print axioms full_clock
#print axioms good412
#print axioms least_full
end BCert.EvenRay
