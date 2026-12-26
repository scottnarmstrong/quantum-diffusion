module

public import QD.Final.Nodes3

/-!
# `QD.Final`: Theorems 1-3 from the proofs of the statements


The modules `QD.Final.Nodes1` to `QD.Final.Nodes3` compose the proofs of 356 statements
(QD and UnboundedSpectral) in topological order, in plain Lean: the theorem of `X` applies its
proof `X.proof` to the theorems of all its declared inputs. The six theorems Lemma 14.16, Lemma
14.9, Lemma 14.3, Lemma 14.8, Proposition 10.3 and Theorem 3.3 declare an unused
input that closes an induction cycle; for them `X.proof_core`, the same proof without its
unused inputs, is applied to the inputs it uses. 
-/

public section

/-- **Theorem 1**, composed from the proofs. -/
theorem QD.Final.theorem1 : QD.Main.Stmt :=
  QD.Final.Main

/-- **Theorems 2 and 3** (Theorem 2, Theorem 3), composed from the proofs. -/
theorem QD.Final.theorems23 : QD.RandomLocal.Stmt :=
  QD.Final.RandomLocal
