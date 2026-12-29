import StitchCost
import StitchCrop
namespace BCert.Stitch
open Second Window
variable {p : Field} {i a n t m T B : Nat} {f : Word} {q r : Price}

/-- A computation starting earlier can simulate every later start
    as far as membership in the output language is concerned. -/
theorem reduce (h : Reading p i a n t (T+m) f) :
    Reading p i a n (t+T) m f := by
  induction T generalizing t with
  | zero => simpa using h
  | succ T ih =>
    rw [show T.succ+m=T+m+1 by omega] at h
    rw [show t+T.succ=t+1+T by omega]
    exact ih (shorter h)

theorem fromZero (h : Reading p i a n 0 T f) (eq : t+m+1=T+1) :
    Reading p i a n t m f := by
  rw [show T=t+m by omega] at h
  simpa using reduce (T:=t) h

theorem payAll (ok : Chain p i (T+1) a n q r) (d : DLaws p)
    (hi : 4≤i) (ha : 1≤a) (h : Reading p i a n 0 T f) (yes : 0<q (f a)) :
    q (f a) + changes f a n ≤ r (f (a+n)) := by
  induction ok with
  | empty => exact Nat.le_refl _
  | @push n b q r s _ step ih =>
    have u := ih (prefixRead h (by omega)) yes
    obtain ⟨t,m,eq,test⟩ := step
    have v := test f (fromZero (suffixRead d hi ha h) eq) (by omega)
    unfold changes at *
    rw [splitCost (by omega : n≤n+b),Nat.add_sub_cancel_left,
      ← Nat.add_assoc,← Nat.add_assoc a n b]
    exact Nat.le_trans (Nat.add_le_add_right u _) v

/-- Merging every tile and taking the longest history gives exactly
    the best bound among these certificates. There may still be a
    gap between this language and the true game. -/
theorem complete (d : DLaws p) (hi : 4≤i) (ha : 1≤a) :
    Limit p i (T+1) a n B ↔
      ∀ w, Reading p i a n 0 T w → changes w a n ≤ B := by
  constructor
  · rintro ⟨r,chain,cap⟩ w ok
    have e : 1+changes w a n ≤ B+1 :=
      Nat.le_trans (payAll chain d hi ha ok (by decide)) (cap _)
    omega
  · intro h
    refine ⟨fun _ => B+1,?_,fun _ => Nat.le_refl _⟩
    have step : Test p i (T+1) (a+0) n (fun _ => 1) (fun _ => B+1) := by
      refine ⟨0,T,by omega,fun w ok _ => ?_⟩
      have := h w ok
      change 1+changes w a n ≤ B+1
      omega
    simpa using Chain.push (Chain.empty a (fun _ => 1)) step

#print axioms reduce
#print axioms payAll
#print axioms complete
end BCert.Stitch
