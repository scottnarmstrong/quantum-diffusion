module

public import QD.Proofs.M5Block.Assemble
public import QD.Statements.M5.Products
public import QD.Statements.Background.CauchyBinet

/-!
# Proof of `QD.M5Block.Stmt` (lemma Lemma 9.8)

Step 1 ((9.21), the lower bound): `Offset`, with the operator norm event of `Net`/`Block`
and the fresh block from Lemma 9.7. Step 2: the real axis by Cauchy–Schwarz with (9.15), (9.18),
(9.19) (`StepA`), the mean value inequality on the disk (`Harmonic`, `Core`), and Fatou's lemma as `ε ↓ 0`. The inputs
are applied to one site (`Assemble`), and the law of the diagonal block at `x` is transferred to that model (`Transfer`).
-/

public section

theorem QD.M5Block.proof : QD.M5Groups.Stmt → QD.M5Polynomial.Stmt → QD.Products.Stmt → QD.M5GaussianClaim.Stmt →
    QD.M5SumClaim.Stmt → QD.CauchyBinet.Stmt → QD.M5Block.Stmt :=
  fun hG hP _ hGC hS _ => QD.M5Block.stmt_of_inputs hG hP hGC hS
