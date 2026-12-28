import EveryWindow
import RunBound
import GameWindows

/-!
A long constant interval on prime-power rows would suffice to
produce infinitely many pairwise compatible additions to {1,2}.
This is an implication. The existence of such intervals remains open.
-/
namespace BCert.Row12.Powers
open BCert.Box BCert.Window Progression UnitRows
variable {L : Set Pos} {k p d j a e w D : ℕ}

theorem atMark (law : IsPSet L) (hk : k%2=1) (pk : 5≤k)
    (miss : ¬Partner k) (ha : 1≤a) (endpt : a+w≤k)
    (existsMark : ∃ r, a≤r ∧ r<a+w ∧ r%2=e ∧ r.Coprime k ∧
      ∃ b, b%2=0 ∧ 0<b ∧ b<k ∧ b*r ≡ 1 [MOD k]) :
    ∃ r, a≤r ∧ r<a+w ∧ (Ends.atHeap L k r ↔ e=0) := by
  obtain ⟨r,l,h,ev,u,b,be,bp,bk,det⟩ := existsMark
  have mk := Ends.certified law hk (by omega : 0<r) (by omega) u be bp bk det
  refine ⟨r,l,h,?_⟩
  rw [Ends.atHeap,Early.fast_probe law pk (by omega),forced law hk miss mk,ev]

/-- The word here uses the original four-heap observations. -/
def Dense (L : Set Pos) (k w : ℕ) :=
  Mixed (Ends.atHeap L k) 1 (k-2) w ∧
  k-1 ≤ (Ends.edges (Ends.atHeap L k) 1 (k-1)+1)*(w-1)

theorem primePower (law : IsPSet L) (hp : p.Prime) (odd : p%2=1)
    (hd : 0<d) (hj : 0<j) (big : 2*d+4<p) (size : barrier d 4 < p)
    (miss : ¬Partner (p^(j*d+1))) :
    Dense L (p^(j*d+1)) (p^(j+2)) := by
  let k := p^(j*d+1)
  have pk : 5 ≤ k := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := by
    have o : Odd k := (Nat.odd_iff.mpr odd).pow
    exact Nat.odd_iff.mp o
  have mixed : Mixed (Ends.atHeap L k) 1 (k-2) (p^(j+2)) := by
    intro a l h
    have gt : a+p^(j+2)≤k := by omega
    obtain ⟨r,u,v,one⟩ := atMark law hk pk miss l gt
      (every hp odd hj hd big size a (by decide : 0<2))
    obtain ⟨s,u',v',zero⟩ := atMark law hk pk miss l gt
      (every hp odd hj hd big size a (by decide : 1<2))
    exact ⟨⟨r,u,v,one.mpr rfl⟩,⟨s,u',v',fun e => (by decide : ¬ (1:ℕ)=0) (zero.mp e)⟩⟩
  refine ⟨mixed,?_⟩
  have cnt := many (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega : j+2≠0) p)) mixed
  rw [Warm.sameCount,show 1+(k-2)=k-1 by omega,show k-2+1=k-1 by omega] at cnt
  exact cnt

theorem retained (s : UnitRows.Course) (inClass : s.has p) (dv : s.m.totient ∣ j) :
    s.has (p^(j*d+1)) := by
  obtain ⟨v,hv⟩ := dv
  have e : p^(j*d) ≡ 1 [MOD s.m] := by
    have h := (Nat.ModEq.pow_totient (Course.free inClass)).pow (v*d)
    rw [← pow_mul, ← Nat.mul_assoc, ← hv, one_pow] at h
    exact h
  have pp : p≤p^(j*d+1) := Nat.le_self_pow (by omega) _
  refine ⟨lt_of_lt_of_le inClass.1 pp,?_,?_⟩
  · exact Nat.odd_iff.mp (Nat.odd_iff.mpr inClass.2.1).pow
  rw [pow_succ]
  have ee := e.mul_right p
  rw [one_mul] at ee
  exact ee.trans inClass.2.2

/-- Failure forces both answers in every window of w sites, where
    w^D is smaller than the row index. The prime p can be arbitrarily
    large and the exponents run through a fixed progression. -/
theorem thin (law : IsPSet L) (none : ¬Family) (D b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧
    ∃ m, 0 < m ∧ ∀ t, 0 < t →
      ∃ w, 1 < w ∧ w^D < p^(m*t+1) ∧ Dense L (p^(m*t+1)) w := by
  obtain ⟨s,_,absent⟩ := emptyCourse none ⟨1,1,0,by decide,by decide,by decide⟩
  let d := D+1
  have hd : 0<d := by unfold d;omega
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+2*d+4+barrier d 4)
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1≤q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨p,by omega,hp,mem.2.1,q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro t ht
  let j := q*t
  have hj : 2*D+1≤j := le_trans hq (Nat.le_mul_of_pos_right q ht)
  have eq : q*d*t+1=j*d+1 := by unfold j;ring
  rw [eq]
  have dv : s.m.totient ∣ j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good := retained (d:=d) s mem dv
  refine ⟨p^(j+2),lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) _),?_,
    primePower law hp mem.2.1 hd (by omega) (by omega) (by omega) (absent _ good)⟩
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right hp.one_lt
  unfold d
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

def Plateau (L : Set Pos) (k D : ℕ) :=
  ∃ a q, 1≤a ∧ a+q≤k ∧ k≤q^D ∧
    ∀ r, a≤r → r<a+q → (Ends.atHeap L k r ↔ Ends.atHeap L k a)

theorem incompatible (hd : Dense L k w) (size : w^D < k) :
    ¬ Plateau L k D := by
  rintro ⟨a,q,ha,up,hq,flat⟩
  have l : w≤q := by
    by_contra no
    have z := Nat.pow_le_pow_left (show q≤w by omega) D
    omega
  obtain ⟨⟨x,p,t,v⟩,⟨y,u,h,n⟩⟩ := hd.1 a ha (by omega)
  exact n ((flat y u (by omega)).mpr ((flat x p (by omega)).mp v))

theorem family_of_plateaux (law : IsPSet L) (D b : ℕ)
    (gap : ∀ p, b < p → p.Prime → p%2=1 →
      ∀ m, 0 < m → ∃ t, 0 < t ∧ Plateau L (p^(m*t+1)) D) :
    Family := by
  by_contra none
  obtain ⟨p,gt,hp,odd,m,hm,all⟩ := thin law none D b
  obtain ⟨t,pt,flat⟩ := gap p gt hp odd m hm
  obtain ⟨w,_,small,dense⟩ := all t pt
  exact incompatible dense small flat

#print axioms atMark
#print axioms primePower
#print axioms thin
#print axioms incompatible
#print axioms family_of_plateaux
end BCert.Row12.Powers
