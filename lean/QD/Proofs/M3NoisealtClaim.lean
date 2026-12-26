module

public import QD.Statements.M3.M3NoisealtClaim
public import QD.Statements.M3.M3Noise
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M3.M3Products
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.NoiseCore
public import QD.Lib.ModDirection
public import QD.Lib.ResidualBox.Core

/-!
# Proof of `QD.M3NoisealtClaim.Stmt` (claim `M3NoisealtClaim`), §7.3

"The noise estimate uses only the Euclidean bound on the inverse in (7.7). When this is given directly, we may take any
`L ≥ 2` and `R ≥ 1` in the next lemma … Its constant is numerical."

The argument of Lemma 7.7 is run at an arbitrary `R ≥ 1`: the trace bound
(7.28) comes from Lemma 6.5 at the numerical bound `‖𝓘‖ + τ‖X⁺‖ ≤ 6` and from `M2CovarianceClaim`, the blocks of
`Φ(f)` from Lemma 7.6 (stated for every `R ≥ 1`), and the sums over the sites from the fourth-power hypothesis
(`QD.Lib.NoiseCore`). The constant `5000 · 2(C_b + 1)` depends only on the constant `C_b` of Lemma 6.5 at `C₀ = 6`, which
is chosen before `c_*`, `a`, `b`. The input Lemma 7.7 itself is not needed.
-/

public section

open scoped Matrix ComplexOrder
open QD.Lib.NoiseCore

namespace QD.M3NoisealtClaim

/-- The trace bound and the fourth-power sums of one resolvent hold for it and for its adjoint, hence for either orientation. -/
lemma oriented {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} (hSs : ∀ x y, S x y = S y x) {s C c : ℝ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hT : TraceBound S C fun ι : CubeDirection Λ M => modDirection S s G (direction S ι))
    (hF : FourthSums c G ∧ FourthSums c Gᴴ) (up : Bool) :
    TraceBound S C (fun ι : CubeDirection Λ M => modDirection S s (if up then G else Gᴴ) (direction S ι)) ∧
      FourthSums c (if up then G else Gᴴ) := by
  cases up
  · refine ⟨hT.conjTranspose hSs fun ι => ?_, hF.2⟩
    exact QD.Lib.modDirection_conjTranspose S s G _ (QD.Lib.Direction.isHermitian_direction S ι)
  · exact ⟨hT, hF.1⟩

theorem proof : QD.M2Bracket.Stmt → QD.M3Noise.Stmt → QD.M3Products.Stmt → QD.M2CovarianceClaim.Stmt →
    QD.M3NoisealtClaim.Stmt := by
  intro hBr _ hPr hCov
  obtain ⟨Cb, hCb, hbr0⟩ := hBr 6 (by norm_num)
  refine ⟨5000 * (2 * (Cb + 1)), by positivity, ?_⟩
  intro cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ hup gf
    υ hυ _ R hR1 S w₁ w₂ hbranch Gf Xp G₁ G₂ h hdata X' D
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hSs : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hτh : (1 - s) * h ^ 2 ≤ 1 := QD.Lib.ResidualBox.tau_mul_height_sq_le _ _ (by linarith) hη0
  -- trace bound and fourth-power sums at each parameter, in either orientation
  have key : ∀ (up : Bool) (w : ℂ), w ∈ ({w₁, w₂} : Set ℂ) →
      TraceBound S (2 * (Cb + 1))
          (fun ι : CubeDirection Λ M => modDirection S s (if up then Gf w else (Gf w)ᴴ) (direction S ι)) ∧
        FourthSums (υ * h) (if up then Gf w else (Gf w)ᴴ) := by
    intro up w hw
    obtain ⟨-, -, hX, hunit, hI, hF⟩ := hdata w hw
    refine oriented hSs ?_ (fourthSums_of_hyp hM hF) up
    exact traceBound_resolvent hCb
      (fun cstar h0 h1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap =>
        (hbr0 cstar h0 h1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap).2.2)
      hCov hc0 hc1 hΛ hc hdeg hM hs0 hs1 hτh (Gf w) hX hunit hI
  obtain ⟨hT₁, hF₁⟩ := key up₁ w₁ (Set.mem_insert _ _)
  obtain ⟨hT₂, hF₂⟩ := key up₂ w₂ (Set.mem_insert_of_mem _ rfl)
  have d : PairData S s (2 * (Cb + 1)) υ h G₁ G₂ :=
    ⟨QD.Lib.Walk.walkMatrix_nonneg hc' hdeg, hSs, QD.Lib.Walk.walkMatrix_row_sum, hM, by positivity, hυ,
      hT₁, hT₂, hF₁, hF₂⟩
  -- Lemma 7.6 at the radius `R`
  obtain ⟨hmain, hbox⟩ := hPr cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 E₁ E₂ η hE₁
    hE₂ hη0 hη1 up₁ up₂ hup gf hbranch R hR1 fun w hw => ⟨(hdata w hw).1, (hdata w hw).2.1, (hdata w hw).2.2.1⟩
  obtain ⟨hP₁, hQ₁⟩ := hmain _ (Set.mem_insert _ _)
  obtain ⟨hP₂, hQ₂⟩ := hmain _ (Set.mem_insert_of_mem _ rfl)
  refine ⟨fun f => ?_, fun f hf x => ?_, fun hww h1 h2 𝒜 => ?_⟩
  · obtain ⟨n₁, k₁, u₁⟩ := hP₁ f
    obtain ⟨n₂, k₂, -⟩ := hP₂ f
    exact d.noise hR1 f k₁ k₂ n₁ n₂ u₁ D
  · obtain ⟨r₁, o₁⟩ := hQ₁ f hf
    obtain ⟨r₂, o₂⟩ := hQ₂ f hf
    exact d.noiserow hR1 f x (r₁ x) (r₂ x) o₁ o₂ D
  · intro f
    obtain ⟨hbf, he₁, hle₁, he₂, hle₂⟩ := hbox hww h1 h2 𝒜
    have hG₁ : G₁ = Gf w₁ := by simp only [G₁, h1, ite_true]
    have hG₂ : G₂ = (Gf w₁)ᴴ := by simp only [G₂, h2, hww, Bool.false_eq_true, ite_false]
    have hbf0 : 0 ≤ M3.boxMass (Xp w₁) f := hbf ▸ sq_nonneg _
    have hQ0 : 0 ≤ M3.boxQ h (Xp w₁) f :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (add_nonneg (euclidNormSq_nonneg _) (euclidNormSq_nonneg _))
    have hpair : ({w₁, w₂} : Finset ℂ) = {w₁} := by rw [← hww]; simp
    have huu : υ * h ^ 2 * ∑ x, M3.uWeight {w₁, w₂} Xp f x ^ 2 ≤ υ * h ^ 4 * (2 * M3.boxQ h (Xp w₁) f) := by
      rw [hpair]
      exact uWeight_sq_le Xp w₁ 𝒜 hυ (Real.rpow_nonneg (by linarith) _)
    have b₁ : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f) ≤ R ^ 2 * h ^ 2 * √(M3.boxMass (Xp w₁) f) := by
      rw [hG₁, hG₂, he₁]
      exact hle₁
    have b₂ : M3.normSchattenM M 2 (M3.productPhi G₂ G₁ f) ≤ R ^ 2 * h ^ 2 * √(M3.boxMass (Xp w₁) f) := by
      rw [hG₁, hG₂, he₂]
      exact hle₂
    exact d.box hR1 f hbf0 hQ0 (hP₁ f).2.1 (hP₂ f).2.1 b₁ b₂ huu D

end QD.M3NoisealtClaim
