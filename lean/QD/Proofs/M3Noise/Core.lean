module

public import QD.Statements.M3.M3Noise
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M3.M3Products
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.Walk
public import QD.Lib.Resolvent
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Lib.SiteTrace
public import Mathlib.Algebra.Order.Chebyshev
public import QD.Lib.NoiseCore

/-!
# Lemma 7.7, up to the adjoint symmetry of the modified directions

`of_conj` is the whole proof, with the identity `V'_ι(G^*) = V'_ι(G)^*` as a hypothesis (it is to be moved to `QD.Lib`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.Lib.Resolvent (blockSq blockSq_nonneg)

namespace QD.M3Noise

open QD.Lib.NoiseCore

/-! ### The lemma -/

theorem of_conj
    (hconj : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (S : Matrix Λ Λ ℝ) (s : ℝ)
      (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Vᴴ = V → modDirection S s Gᴴ V = (modDirection S s G V)ᴴ) :
    QD.M2Bracket.Stmt → QD.M2Continuation.Stmt → QD.M3Products.Stmt → QD.M2CovarianceClaim.Stmt →
      QD.M3Noise.Stmt := by
  intro hBr _ hPr hCov cstar hc0 hc1 a b ha hab hb
  obtain ⟨Cb, hCb, hbr0⟩ := hBr 6 (by norm_num)
  have hbr := fun cstar (h0 : 0 < cstar) (h1 : cstar ≤ 1 / 12) n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap =>
    (hbr0 cstar h0 h1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap).2.2
  refine ⟨5000 * (2 * (Cb + 1)), 2, by positivity, le_rfl, ?_⟩
  intro ν₀ hν₀ _ L hL n Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ hup gf υ hυ _
    S w₁ w₂ hbranch Gf Xp G₁ G₂ h R hdata X' D
  have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) hν₀.le
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hh0 : 0 ≤ h := Real.rpow_nonneg (by linarith) _
  have hc0' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc0' hdeg
  have hSs : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSr : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  set C₁ : ℝ := 2 * (Cb + 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  -- the size hypotheses at both parameters
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set ℂ) := Set.mem_insert _ _
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set ℂ) := Set.mem_insert_of_mem _ rfl
  have hτh : (1 - s) * h ^ 2 ≤ 1 := by
    have hsum : 0 ≤ 1 - s + η := by linarith
    have e : h ^ 2 = (1 - s + η)⁻¹ := by
      change ((1 - s + η) ^ (-(1 / 2 : ℝ))) ^ 2 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsum]
      norm_num [Real.rpow_neg_one]
    rw [e, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) hsum
  have hTB : ∀ w ∈ ({w₁, w₂} : Set ℂ),
      TraceBound S C₁ (fun ι : CubeDirection Λ M => modDirection S s (Gf w) (direction S ι)) ∧
      TraceBound S C₁ (fun ι : CubeDirection Λ M => modDirection S s (Gf w)ᴴ (direction S ι)) := by
    intro w hw
    obtain ⟨-, -, hX, hunit, hI, -⟩ := hdata w hw
    have hn := traceBound_resolvent hCb hbr hCov hc0 hc1 hΛ hc hdeg hM hs0 hs1 hτh (Gf w) hX hunit hI
    exact ⟨hn, hn.conjTranspose hSs fun ι =>
      hconj Λ M S s (Gf w) _ (QD.Lib.Direction.isHermitian_direction S ι)⟩
  have hF : ∀ w ∈ ({w₁, w₂} : Set ℂ), FourthSums (υ * h) (Gf w) ∧ FourthSums (υ * h) (Gf w)ᴴ :=
    fun w hw => fourthSums_of_hyp hM (hdata w hw).2.2.2.2.2
  have hG : ∀ (up : Bool) (w : ℂ), w ∈ ({w₁, w₂} : Set ℂ) →
      TraceBound S C₁ (fun ι : CubeDirection Λ M =>
        modDirection S s (if up then Gf w else (Gf w)ᴴ) (direction S ι)) ∧
      FourthSums (υ * h) (if up then Gf w else (Gf w)ᴴ) := by
    intro up w hw
    cases up
    · exact ⟨(hTB w hw).2, (hF w hw).2⟩
    · exact ⟨(hTB w hw).1, (hF w hw).1⟩
  obtain ⟨hT₁, hF₁⟩ := hG up₁ w₁ hw₁
  obtain ⟨hT₂, hF₂⟩ := hG up₂ w₂ hw₂
  have d : PairData S s C₁ υ h G₁ G₂ := ⟨hS, hSs, hSr, hM, hC₁0, hυ, hT₁, hT₂, hF₁, hF₂⟩
  obtain ⟨hmain, hbox⟩ := hPr cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 E₁ E₂ η hE₁
    hE₂ hη0 hη1 up₁ up₂ hup gf hbranch R hR1 (fun w hw => ⟨(hdata w hw).1, (hdata w hw).2.1, (hdata w hw).2.2.1⟩)
  have hΦ := hmain (M3.productPhi G₁ G₂) (Set.mem_insert _ _)
  have hΦ' := hmain (M3.productPhi G₂ G₁) (Set.mem_insert_of_mem _ rfl)
  refine ⟨fun f => ?_, fun f hf x => ?_, fun hww h1 h2 𝒜 => ?_⟩
  · exact d.noise hR1 f (hΦ.1 f).2.1 (hΦ'.1 f).2.1 (hΦ.1 f).1 (hΦ'.1 f).1 (hΦ.1 f).2.2 D
  · exact d.noiserow hR1 f x ((hΦ.2 f hf).1 x) ((hΦ'.2 f hf).1 x) (hΦ.2 f hf).2 (hΦ'.2 f hf).2 D
  · intro f
    obtain ⟨hbf, he1, hle1, he2, hle2⟩ := hbox hww h1 h2 𝒜
    have hG₁ : G₁ = Gf w₁ := by simp only [G₁, h1, ite_true]
    have hG₂ : G₂ = (Gf w₁)ᴴ := by simp [G₂, h2, hww]
    have hU : ({w₁, w₂} : Finset ℂ) = {w₁} := by rw [← hww]; simp
    have hbf0 : 0 ≤ M3.boxMass (Xp w₁) f := hbf ▸ sq_nonneg _
    have hQ0 : 0 ≤ M3.boxQ h (Xp w₁) f :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (add_nonneg (euclidNormSq_nonneg _) (euclidNormSq_nonneg _))
    have huu : υ * h ^ 2 * ∑ x, M3.uWeight {w₁, w₂} Xp f x ^ 2 ≤ υ * h ^ 4 * (2 * M3.boxQ h (Xp w₁) f) := by
      rw [hU]
      exact uWeight_sq_le Xp w₁ 𝒜 hυ hh0
    have hA1 : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f) ≤ R ^ 2 * h ^ 2 * √(M3.boxMass (Xp w₁) f) := by
      rw [hG₁, hG₂]
      exact he1.le.trans hle1
    have hA2 : M3.normSchattenM M 2 (M3.productPhi G₂ G₁ f) ≤ R ^ 2 * h ^ 2 * √(M3.boxMass (Xp w₁) f) := by
      rw [hG₁, hG₂]
      exact he2.le.trans hle2
    exact d.box hR1 f hbf0 hQ0 (hΦ.1 f).2.1 (hΦ'.1 f).2.1 hA1 hA2 huu D

end QD.M3Noise
