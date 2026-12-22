import RayLink
namespace BCert.RaySymbolic
open RayGap
variable {L : Set BCert.Pos} {k b r x y n l : ℕ}

/-- Phase and initial-segment length for a whole normalized game row. -/
def HasSegment (L : Set BCert.Pos) (k b : ℕ) : Prop :=
  ∃ r l, r%2=(b/(2*k))%2 ∧ Segment k l (column L k b r)

/-- Every actual row with b ≡ 1 mod 2k has the same form if its seed row does. -/
theorem along (law : BCert.IsPSet L) (hk : 0<k) (base : HasSegment L k 1)
    (ray : b%(2*k)=1) : HasSegment L k b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases e : b=1
    · subst b; exact base
    have big : 2*k<b := by
      by_contra h
      rcases lt_or_eq_of_le (le_of_not_gt h) with h | h
      · exact e (by rwa [Nat.mod_eq_of_lt h] at ray)
      · rw [h,Nat.mod_self] at ray
        contradiction
    have prev : (b-2*k)%(2*k)=1 := by
      rw [←Nat.add_mod_right (b-2*k),Nat.sub_add_cancel big.le,ray]
    obtain ⟨r,l,hr,old⟩ := ih (b-2*k) (by omega) prev
    obtain ⟨t,_,_,new⟩ := transfer old (link law hk ray big r)
    refine ⟨r+(2*t+1)*b,k-1-t,?_,?_⟩
    · have odd : b%2=1 := by
        have h := Nat.mod_add_div b (2*k)
        rw [ray,Nat.mul_assoc] at h
        omega
      have div : b/(2*k)=(b-2*k)/(2*k)+1 := by
        obtain ⟨x,hx⟩ : ∃ x, b=x+2*k := ⟨b-2*k,by omega⟩
        rw [hx,Nat.add_sub_cancel,Nat.add_div_right _ (by omega)]
      rw [Nat.add_mod,hr,Nat.mul_mod (2*t+1),odd,show (2*t+1)%2=1 by omega]
      omega
    · have e : (fun i => column L k b r (2*t+1+i)) = column L k b (r+(2*t+1)*b) := by
        funext i
        unfold column
        rw [Nat.add_mul,Nat.add_assoc]
      rwa [e] at new

/-- Conditional version with the phase measured against any chosen base row. -/
theorem advance (law : BCert.IsPSet L) (hk : 0<k) (ray : b%(2*k)=1)
    (big : 2*k<b) (old : Segment k l (column L k (b-2*k) r)) :
    ∃ t, l≤t ∧ t<k ∧ Segment k (k-1-t) (column L k b (r+(2*t+1)*b)) := by
  obtain ⟨t,h,j,new⟩ := transfer old (link law hk ray big r)
  refine ⟨t,h,j,?_⟩
  have e : (fun i => column L k b r (2*t+1+i)) = column L k b (r+(2*t+1)*b) := by
    funext i
    unfold column
    rw [Nat.add_mul,Nat.add_assoc]
  rwa [e] at new

#print axioms advance
#print axioms along
end BCert.RaySymbolic
