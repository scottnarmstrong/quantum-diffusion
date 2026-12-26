module

public import Comparator.Main.SolutionBasic
import QD.Final

/-!
# Proof of the challenge

The copied definitions unfold to those of the library, and the library proves the statements.
-/

namespace QDComparator.Main

public theorem main : Theorem1 ∧ Theorems2and3 := 
  ⟨QD.Final.theorem1, QD.Final.theorems23⟩

end QDComparator.Main
