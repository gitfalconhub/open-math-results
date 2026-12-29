import RouteRead

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

variable {p : Field} {r a n : Nat}

theorem exact_word (h : phase p r a) (hr : 3≤r) (ev : r%2=0) (ha : a%2=0)
    (len : 2*n<r) :
    changes (GapCut.sample (p.E r) a) 0 n =
      weight p r (a+1) (follow p r (a+1+r+1) n) := by
  let w := follow p r (a+1+r+1) n
  have s : ∀ j, w (a+1+j+r+1) ↔ j<2*n := by
    intro j
    rw [show w (a+1+j+r+1) ↔ a+1+j+r+1<a+1+r+1+2*n from target p r (by omega)]
    omega
  have d : ∀ j, w (a+1+2+j+r-1) ↔ j<2*n := by
    intro j
    rw [show w (a+1+2+j+r-1) ↔ a+1+2+j+r-1<a+1+r+1+2*n from target p r (by omega)]
    omega
  have z : ∀ u, a<u → bit (carry p r u)=0 := by
    intro u le
    simp [carry,bit,front_at h hr ev le,h u le]
    omega
  have u : total (fun t => bit (w (t+2)) * bit (carry p r t)) (a+1+r-1) 2=0 := by
    simp only [total,z _ (show a<a+1+r-1 by omega),
      z _ (show a<a+1+r-1+1 by omega),Nat.mul_zero,Nat.add_zero]
  rw [sums h hr ev ha,weight]
  rw [trim (f:=fun t => bit (short p r t)) (w:=fun t => w (t+r+1))
        (show 2*n≤r+1 by omega) s,
      trim (f:=fun t => bit (long p r t)) (w:=fun t => w (t+r-1))
        (show 2*n≤r-1 by omega) d,u,show a+1+2=a+3 by omega]
  omega

#print axioms exact_word
end Track
end
end BCert.RiseTransfer
