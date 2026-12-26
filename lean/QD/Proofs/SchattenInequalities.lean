module

public import QD.Statements.Background.SchattenInequalities
public import QD.Proofs.SchattenInequalities.Triangle

/-!
# Proof of `QD.SchattenInequalities.Stmt` (`SchattenInequalities`)

Through the decreasing singular values `sv Z k` (square roots of the ordered eigenvalues of `Z^* Z`) and the best
approximation by matrices of rank `≤ k` (`SingularValues`):

* Weyl's inequality `s_{i+j}(AB) ≤ s_i(A) s_j(B)` and the ideal bounds `s_i(AZ) ≤ ‖A‖ s_i(Z)`, `s_i(ZB) ≤ s_i(Z) ‖B‖`, and
  `‖Z‖ ≤ s_0(Z)` (`Weyl`), which give the ideal property and `‖Z‖ ≤ ‖Z‖_p` (`Ideal`);
* Hölder for products with the constant `2^{1/r}` (Weyl and Hölder for sequences), the constant removed by tensor powers
  (`Tensor`, `Holder`); trace Hölder from `|Tr X| ≤ ‖X‖_1`;
* adjoint invariance from `X^{#n} χ_{ZZ^*} = X^{#m} χ_{Z^*Z}` (`Spectral`);
* the triangle inequality by duality with `W = U diag(λ^{(p-2)/2}) U^* X^*` (`Triangle`).
-/

@[expose] public section

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm

theorem proof : QD.SchattenInequalities.Stmt := by
  intro l m n _ _ _ _ _ _
  refine ⟨fun p hp A B => schattenNorm_add_le hp A B,
    fun p hp Z => schattenNorm_conjTranspose (by linarith) Z,
    fun p q r hp hq hr h A B => schattenNorm_mul_le hp hq hr h A B,
    fun p q hp hq h A B => norm_trace_mul_le hp.le hq.le h A B,
    fun A B => norm_trace_mul_le_one A B,
    fun p hp A Z => schattenNorm_mul_le_left (by linarith) A Z,
    fun p hp Z B => schattenNorm_mul_le_right (by linarith) Z B,
    fun p hp Z => norm_le_schattenNorm (by linarith) Z⟩

end QD.SchattenInequalities
