import Mathlib.Tactic

namespace Odd50GreedyWitness

-- Enumerates one sum for each subset of the indexed list, including empty.
def sums : List ℤ → List ℤ
  | [] => [0]
  | x :: xs => sums xs ++ (sums xs).map (fun y => x + y)

def A : List ℤ := [289,213,175,159,157,145,143,141,133,129,127,121,119,113,111,109,107,105,103,101,99,97,95,91,89,87,85,83,81,73,71,69,67,65,57,53,51,45,43,41,33,31,29,27,25,23,15,13,11,3]
def B : List ℤ := [289,213,175,159,157,145]
def T : List ℤ := [3,11,13,15,33,65,133,289]
-- For every excluded x, these are two subset sums u,v with x=u-v.
def W : List (ℤ × ℤ × ℤ) := [(143,302,159),(141,316,175),(133,491,358),(129,304,175),(127,302,175),(121,334,213),(119,332,213),(113,547,434),(111,545,434),(109,479,370),(107,320,213),(105,477,372),(103,316,213),(101,547,446),(99,388,289),(97,545,448),(95,529,434),(91,304,213),(89,302,213),(87,533,446),(85,533,448),(83,372,289),(81,370,289),(73,461,388),(71,517,446),(69,358,289),(67,515,448),(65,529,464),(57,491,434),(53,517,464),(51,515,464),(45,334,289),(43,332,289),(41,502,461),(33,479,446),(31,320,289),(29,477,448),(27,316,289),(25,502,477),(23,502,479),(15,304,289),(13,302,289),(11,502,491),(3,464,461)]

theorem main :
    Odd50GreedyWitness.A.length = 50 ∧ Odd50GreedyWitness.A.Nodup ∧
    Odd50GreedyWitness.A.all (fun x => decide (0 < x ∧ x % 2 = 1)) = true ∧
    Odd50GreedyWitness.A.Pairwise (fun x y => y < x) ∧
    Odd50GreedyWitness.B.length = 6 ∧ Odd50GreedyWitness.A.take 6 = Odd50GreedyWitness.B ∧
    (Odd50GreedyWitness.sums Odd50GreedyWitness.B).Nodup ∧
    Odd50GreedyWitness.W.map Prod.fst = Odd50GreedyWitness.A.drop 6 ∧
    Odd50GreedyWitness.W.all (fun w => decide (w.1 = w.2.1 - w.2.2) &&
      (Odd50GreedyWitness.sums Odd50GreedyWitness.B).contains w.2.1 &&
      (Odd50GreedyWitness.sums Odd50GreedyWitness.B).contains w.2.2) = true ∧
    Odd50GreedyWitness.T.length = 8 ∧ Odd50GreedyWitness.T.Nodup ∧
    Odd50GreedyWitness.T.all (fun x => Odd50GreedyWitness.A.contains x) = true ∧
    (Odd50GreedyWitness.sums Odd50GreedyWitness.T).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Odd50GreedyWitness
