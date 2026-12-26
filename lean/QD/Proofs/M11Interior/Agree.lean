module

public import QD.Proofs.M11Interior.Compare
public import QD.Statements.M2.M2Agreement
public import QD.Lib.M9FullCore.Rows

/-!
# Lemma 16.7: Lemma 6.17 for a cube and a subcube (proof of Lemma 16.7)
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

/-- The hypotheses of Lemma 6.17 for a cube and a subcube at the same Brownian input. -/
lemma agree_of (hA : QD.M2Agreement.Stmt) {B : ℝ} (hB : 1 ≤ B) : AgreeClause B := by
  obtain ⟨c, J₀, -, -, h⟩ := hA B hB
  refine ⟨J₀, fun N hN => ?_⟩
  obtain ⟨CN, hCN, h⟩ := h N hN
  refine ⟨CN, hCN, ?_⟩
  intro J hJ hJ0 n hn hnB Λ Λ' hsub n' hΛ hΛ' hn' cstar hc0 hc1 cf hc hdeg M hM Ω W s ω E hE g₁ g₂ H₁ H₂
    h1 h2 h3 h4 h5 h6 u1 u2
  have e : ∀ {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ), matOpNorm A = ‖A‖ := fun A => by
    rw [matOpNorm, Matrix.cstar_norm_def]
  have key := h J n hJ hn hnB Λ Λ' hsub n n' hΛ hΛ' le_rfl hn' cstar hc0 hc1 cf cf hc hdeg hc hdeg M hM H₁ H₂
    h1 h2 h3 h4 ((e _).trans_le h5) ((e _).trans_le h6) E g₁ g₂ hE u1 u2
    (QD.Lib.M9FullCore.agreeSites Λ Λ') (QD.Lib.M9FullCore.agreeSites_subset Λ Λ')
    (fun x hx y => QD.Lib.M9FullCore.rows_agree hsub cf W s ω x hx y)
  obtain ⟨⟨k1, k2, -, -⟩, -, k3⟩ := key
  have e10 : J ^ (10 : ℝ) = J ^ 10 := by exact_mod_cast Real.rpow_natCast J 10
  refine ⟨((e _).symm.trans_le k1).trans_eq e10, ((e _).symm.trans_le k2).trans_eq e10, fun x hx => k3 x fun y hy hyA => ?_⟩
  refine hx y hy fun hin => hyA ?_
  unfold QD.Lib.M9FullCore.agreeSites
  exact Finset.mem_filter.2 hin

end QD.M11Interior
