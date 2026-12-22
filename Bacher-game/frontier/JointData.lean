import PackedPlans
import SeventyCheck

/- A vertex i represents the candidate 48i. Edges are stated explicitly
   to make them usable without running the search. They are checked against
   every game test in JointPairTest and connected to Good below. -/
namespace BCert.Seventy
open Packed
set_option maxRecDepth 4096

def pairs : List (ℕ × ℕ) := [
  (1,6),(1,8),(1,10),(1,12),(1,14),(1,16),(1,18),(1,20),(1,22),(1,24),
  (1,26),(1,32),(1,34),(1,36),(1,38),(1,40),(1,42),(1,44),(1,46),(1,48),
  (1,50),(1,54),(1,58),(1,60),(1,62),(1,68),(2,9),(2,13),(2,33),(2,37),
  (2,69),(3,17),(3,23),(3,29),(3,35),(3,47),(4,18),(4,19),(4,25),(4,26),
  (4,27),(4,34),(4,35),(4,43),(4,57),(5,49),(5,70),(6,49),(7,8),(8,39),
  (8,50),(8,55),(8,66),(8,70),(9,17),(9,43),(9,58),(10,24),(10,25),(11,25),
  (11,70),(12,26),(12,58),(13,14),(13,54),(13,58),(14,25),(16,33),(16,34),
  (16,67),(17,34),(18,37),(19,20),(19,37),(19,38),(20,41),(22,45),(22,60),
  (23,46),(23,62),(25,64),(27,36),(27,41),(27,66),(29,64),(29,66),(35,63),
  (39,40),(41,42),(43,66),(49,68),(67,68)]

def isolated : List ℕ := [15,21,28,30,31,51,52,53,56,59,61,65]
def blockA : List (ℕ × ℕ) := [(8,50),(10,24),(12,26),(16,34)]
def blockB : List (ℕ × ℕ) := [(12,58),(22,60)]

def bit (g : Grid) (n : ℕ) (c : List ℕ) (x : ℕ) : Option Bool :=
  (reader g n c).map (fun z => z.testBit x)

def verifyPair (g : Grid) (n i j : ℕ) : Bool :=
  report (fun c => bit g n (48*i::c) (48*j)) seed.sublists
    (decide ((i,j) ∈ pairs))

def pairCheck (g : Grid) (n m : ℕ) : Bool :=
  validGrid g n &&
    scan (fun j => scan (fun i => verifyPair g n i j) (j-1)) m

def misses (g : Grid) (n d : ℕ) (a : List ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  validGrid g n &&
    ts.all (fun v => decide (0 < d*v.2 ∧ d*v.2 ≤ n) &&
      (bit g n (d*v.1::a) (d*v.2) == some false))

end BCert.Seventy
