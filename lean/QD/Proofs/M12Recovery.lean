module

public import QD.Statements.M12.M12rangeClaim
public import QD.Statements.M12.M12Recovery
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Lemma 17.4, §17.4

The point values of the symbol on the seven frequencies determine `(ρ, a)` by explicit formulas, quantitatively; the difference of
two symbols is Lipschitz in the frequency with a constant proportional to the difference of the parameters; and the weight
`(2π)^{-3} |f̂₀|²` has mass one and a finite first moment (Plancherel). Hence the seven averages at a large `R` still determine the
parameters. The input `M12rangeClaim` is not used.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform Matrix RealInnerProductSpace

namespace QD.M12Recovery

/-- The sum of the moduli of the entries. -/
private noncomputable def entrySum (b : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, |b i j|

private lemma entrySum_nonneg (b : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ entrySum b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_bilin_le (b : Matrix (Fin 3) (Fin 3) ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |x.ofLp ⬝ᵥ (b *ᵥ y.ofLp)| ≤ entrySum b * (‖x‖ * ‖y‖) := by
  rw [entrySum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le y j) (abs_nonneg _)
    (norm_nonneg _)) (abs_nonneg _)

private lemma matOpNorm_le_entrySum (b : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm b ≤ entrySum b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (entrySum_nonneg b) fun v => ?_
  set z := Matrix.toEuclideanCLM (𝕜 := ℝ) b v with hz
  have h1 : ‖z‖ ^ 2 ≤ entrySum b * (‖v‖ * ‖z‖) := by
    have h : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ (b *ᵥ v.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hz,
        Matrix.ofLp_toEuclideanCLM]
    rw [h, mul_comm ‖v‖]
    exact (le_abs_self _).trans (abs_bilin_le b z v)
  rcases (norm_nonneg z).lt_or_eq with h0 | h0
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith
  · rw [← h0]
    exact mul_nonneg (entrySum_nonneg b) (norm_nonneg v)

/-- The denominator `ξᵗaξ + ρ/v` of the symbol. -/
private noncomputable def den (v ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.ofLp ⬝ᵥ (a *ᵥ x.ofLp) + ρ / v

private lemma responseSymbol_eq (v ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    responseSymbol v ρ a x = ρ ^ 2 / den v ρ a x := rfl

private lemma quad_add_sub (b : Matrix (Fin 3) (Fin 3) ℝ) (x h : EuclideanSpace ℝ (Fin 3)) :
    (x + h).ofLp ⬝ᵥ (b *ᵥ (x + h).ofLp) - x.ofLp ⬝ᵥ (b *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ (b *ᵥ h.ofLp) + h.ofLp ⬝ᵥ (b *ᵥ (x + h).ofLp) := by
  simp only [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

private lemma abs_quad_add_sub_le (b : Matrix (Fin 3) (Fin 3) ℝ) (x h : EuclideanSpace ℝ (Fin 3)) (hh : ‖h‖ ≤ 1) :
    |(x + h).ofLp ⬝ᵥ (b *ᵥ (x + h).ofLp) - x.ofLp ⬝ᵥ (b *ᵥ x.ofLp)| ≤
      2 * entrySum b * (1 + ‖x‖ ^ 2) * ‖h‖ := by
  rw [quad_add_sub]
  refine (abs_add_le _ _).trans ((add_le_add (abs_bilin_le b x h) (abs_bilin_le b h (x + h))).trans ?_)
  have h1 : ‖x + h‖ ≤ ‖x‖ + 1 := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖x‖ + ‖x + h‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (entrySum_nonneg b) (norm_nonneg h))
  linarith

private lemma abs_entry_le {cstar ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hc : 0 < cstar)
    (ha : InCoeffRange cstar ρ a) (i j : Fin 3) : |a i j| ≤ 1 := by
  obtain ⟨-, -, hs, hl⟩ := ha
  have h0 : ∀ ξ : Fin 3 → ℝ, 0 ≤ ξ ⬝ᵥ (a *ᵥ ξ) ∧ ξ ⬝ᵥ (a *ᵥ ξ) ≤ 1 / 2 * ξ ⬝ᵥ ξ := fun ξ =>
    ⟨(mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_self_nonneg (ξ k))).trans (hl ξ).1, (hl ξ).2⟩
  have hsym : a j i = a i j := hs.apply i j
  have hq : ∀ k : Fin 3, 0 ≤ a k k ∧ a k k ≤ 1 / 2 := fun k => by
    simpa using h0 (Pi.single k 1)
  rcases eq_or_ne i j with rfl | hij
  · rw [abs_of_nonneg (hq i).1]
    linarith [(hq i).2]
  have h := h0 (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one, single_dotProduct,
    Matrix.col_apply, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne hij.symm, add_zero, zero_add, hsym] at h
  rw [abs_le]
  constructor <;> linarith [(hq i).1, (hq i).2, (hq j).1, (hq j).2, h.1, h.2]

private lemma entrySum_le {cstar ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hc : 0 < cstar)
    (ha : InCoeffRange cstar ρ a) : entrySum a ≤ 9 := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_entry_le hc ha i j).trans_eq ?_
  norm_num

private lemma den_lower {cstar v ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12)
    (hv : 0 < v) (hv1 : v ≤ 1) (ha : InCoeffRange cstar ρ a) (x : EuclideanSpace ℝ (Fin 3)) :
    cstar / 4 * (1 + ‖x‖ ^ 2) ≤ den v ρ a x ∧ 1 / 2 ≤ den v ρ a x := by
  have hq := (ha.2.2.2 x.ofLp).1
  have e : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  rw [e] at hq
  have hρ : 1 / 2 ≤ ρ / v := by
    rw [le_div_iff₀ hv]
    nlinarith [ha.1]
  have h0 : 0 ≤ cstar / 4 * ‖x‖ ^ 2 := by positivity
  unfold den
  exact ⟨by linarith, by linarith⟩

/-- `|ρ-ρ'|` plus the sum of the moduli of the entries of `a-a'`. -/
private noncomputable def dist₁ (ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := |ρ - ρ'| + entrySum (a - a')

/-- The difference of two symbols. -/
private noncomputable def symDiff (v ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  responseSymbol v ρ a x - responseSymbol v ρ' a' x

private lemma symDiff_eq {v ρ ρ' : ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : den v ρ a x ≠ 0) (h' : den v ρ' a' x ≠ 0) :
    symDiff v ρ ρ' a a' x = (ρ ^ 2 - ρ' ^ 2) * (1 / den v ρ a x) -
      ρ' ^ 2 * ((den v ρ a x - den v ρ' a' x) / (den v ρ a x * den v ρ' a' x)) := by
  rw [symDiff, responseSymbol_eq, responseSymbol_eq]
  field_simp
  ring

private lemma den_sub_eq (v ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    den v ρ a x - den v ρ' a' x = x.ofLp ⬝ᵥ ((a - a') *ᵥ x.ofLp) + (ρ - ρ') / v := by
  simp only [den, Matrix.sub_mulVec, dotProduct_sub]
  ring

private lemma abs_den_sub_le {v₀ v ρ ρ' : ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ} (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1)
    (hv : v₀ ≤ v) (x : EuclideanSpace ℝ (Fin 3)) :
    |den v ρ a x - den v ρ' a' x| ≤ 1 / v₀ * dist₁ ρ ρ' a a' * (1 + ‖x‖ ^ 2) := by
  rw [den_sub_eq]
  have hK : 1 ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; linarith
  have h1 : |x.ofLp ⬝ᵥ ((a - a') *ᵥ x.ofLp)| ≤ 1 / v₀ * entrySum (a - a') * ‖x‖ ^ 2 := by
    refine (abs_bilin_le _ x x).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_left (entrySum_nonneg _) hK
  have h2 : |(ρ - ρ') / v| ≤ 1 / v₀ * |ρ - ρ'| := by
    rw [abs_div, abs_of_pos (hv₀.trans_le hv), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hv₀ hv
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 0 ≤ 1 / v₀ * entrySum (a - a') := mul_nonneg (by positivity) (entrySum_nonneg _)
  have h4 : 0 ≤ 1 / v₀ * |ρ - ρ'| * ‖x‖ ^ 2 := by positivity
  rw [dist₁]
  nlinarith

private lemma abs_sq_sub_le {ρ ρ' : ℝ} (h : 1 / 2 ≤ ρ) (h2 : ρ ≤ 2) (h' : 1 / 2 ≤ ρ') (h2' : ρ' ≤ 2) :
    |ρ ^ 2 - ρ' ^ 2| ≤ 4 * |ρ - ρ'| := by
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Algebra of the increment of `E/(DD')`, with `E = D - D'`. -/
private lemma abs_quot_sub_le {D₀ D₁ F₀ F₁ E₀ E₁ N μ L K δ t : ℝ} (hμ : 0 < μ) (hN : 1 ≤ N) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hD₀ : μ * N ≤ D₀) (hD₁ : μ * N ≤ D₁) (hF₀ : μ * N ≤ F₀) (hF₁ : μ * N ≤ F₁)
    (hE₀ : |E₀| ≤ K * δ * N) (hE : |E₁ - E₀| ≤ L * δ * N * t) (hD : |D₁ - D₀| ≤ L * N * t)
    (hF : |F₁ - F₀| ≤ L * N * t) :
    |E₁ / (D₁ * F₁) - E₀ / (D₀ * F₀)| ≤ (L / μ ^ 2 + 2 * (K * L) / μ ^ 3) * δ * t := by
  have hN0 : 0 < N := by linarith
  have hμN : 0 < μ * N := mul_pos hμ hN0
  have p₀ : 0 < D₀ := hμN.trans_le hD₀
  have p₁ : 0 < D₁ := hμN.trans_le hD₁
  have q₀ : 0 < F₀ := hμN.trans_le hF₀
  have q₁ : 0 < F₁ := hμN.trans_le hF₁
  have e : E₁ / (D₁ * F₁) - E₀ / (D₀ * F₀) = (E₁ - E₀) / (D₁ * F₁) - E₀ * (D₁ - D₀) / (D₀ * D₁ * F₁) -
      E₀ * (F₁ - F₀) / (D₀ * F₀ * F₁) := by
    field_simp
    ring
  have h1 : |(E₁ - E₀) / (D₁ * F₁)| ≤ L / μ ^ 2 * δ * t := by
    rw [abs_div, abs_of_pos (mul_pos p₁ q₁), div_le_iff₀ (mul_pos p₁ q₁)]
    refine hE.trans ?_
    have : L * δ * N * t ≤ L / μ ^ 2 * δ * t * (μ * N * (μ * N)) := by
      have e' : L / μ ^ 2 * δ * t * (μ * N * (μ * N)) = L * δ * N * t * N := by field_simp
      rw [e']
      exact le_mul_of_one_le_right (by positivity) hN
    refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul hD₁ hF₁ hμN.le p₁.le) (by positivity))
  have h2 : ∀ G H J W : ℝ, μ * N ≤ G → μ * N ≤ H → μ * N ≤ J → |W| ≤ L * N * t →
      |E₀ * W / (G * H * J)| ≤ K * L / μ ^ 3 * δ * t := by
    intro G H J W hG hH hJ hW
    have pG : 0 < G := hμN.trans_le hG
    have pH : 0 < H := hμN.trans_le hH
    have pJ : 0 < J := hμN.trans_le hJ
    have pP : 0 < G * H * J := by positivity
    rw [abs_div, abs_of_pos pP, div_le_iff₀ pP, abs_mul]
    refine (mul_le_mul hE₀ hW (abs_nonneg _) (by positivity)).trans ?_
    have e' : K * L / μ ^ 3 * δ * t * (μ * N * (μ * N) * (μ * N)) = K * δ * N * (L * N * t) * N := by
      field_simp
    have : K * δ * N * (L * N * t) ≤ K * L / μ ^ 3 * δ * t * (μ * N * (μ * N) * (μ * N)) := by
      rw [e']
      exact le_mul_of_one_le_right (by positivity) hN
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (mul_le_mul hG hH hμN.le pG.le) hJ hμN.le (mul_pos pG pH).le
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1
    (h2 D₀ D₁ F₁ _ hD₀ hD₁ hF₁ hD))) (h2 D₀ F₀ F₁ _ hD₀ hF₀ hF₁ hF)).trans_eq ?_)
  ring

/-- The difference of two symbols is Lipschitz in the frequency, with a constant proportional to the distance of the
parameters (the paper's bound on `∇_ξ ∇_{(ρ,a)} Φ`). -/
private lemma symDiff_lipschitz (cstar v₀ : ℝ) (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, v₀ ≤ v → v ≤ 1 → ∀ (ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ),
      InCoeffRange cstar ρ a → InCoeffRange cstar ρ' a' → ∀ x h : EuclideanSpace ℝ (Fin 3),
        |symDiff v ρ ρ' a a' (x + h) - symDiff v ρ ρ' a a' x| ≤ C * dist₁ ρ ρ' a a' * ‖h‖ := by
  set κ := cstar / 4 with hκ
  set μ := κ / 3 with hμ
  set K := 1 / v₀ with hK
  have κ0 : 0 < κ := by positivity
  have μ0 : 0 < μ := by positivity
  have K0 : 0 < K := by positivity
  set Cn : ℝ := 4 * (18 / μ ^ 2) + 4 * (18 / μ ^ 2 + 2 * (K * 18) / μ ^ 3) with hCn
  set Cf : ℝ := 2 * (4 * 2 + 4 * (2 * K / κ)) with hCf
  have Cn0 : 0 ≤ Cn := by positivity
  have Cf0 : 0 ≤ Cf := by positivity
  refine ⟨Cn + Cf, by positivity, fun v hv hv1 ρ ρ' a a' ha ha' x h => ?_⟩
  have v0 : 0 < v := hv₀.trans_le hv
  set δ := dist₁ ρ ρ' a a' with hδ
  have δ0 : 0 ≤ δ := add_nonneg (abs_nonneg _) (entrySum_nonneg _)
  have hρδ : |ρ - ρ'| ≤ δ := le_add_of_nonneg_right (entrySum_nonneg _)
  have hsq : |ρ ^ 2 - ρ' ^ 2| ≤ 4 * δ :=
    (abs_sq_sub_le ha.1 ha.2.1 ha'.1 ha'.2.1).trans (by linarith)
  have hρ' : |ρ' ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [ha'.1, ha'.2.1]
  have low := fun y => den_lower hc0 hc v0 hv1 ha y
  have low' := fun y => den_lower hc0 hc v0 hv1 ha' y
  have pos : ∀ y, 0 < den v ρ a y := fun y => lt_of_lt_of_le (by norm_num) (low y).2
  have pos' : ∀ y, 0 < den v ρ' a' y := fun y => lt_of_lt_of_le (by norm_num) (low' y).2
  have hE := fun y => abs_den_sub_le (ρ := ρ) (ρ' := ρ') (a := a) (a' := a') hv₀ hv₀1 hv y
  rcases le_or_gt ‖h‖ 1 with hh | hh
  swap
  · have bd : ∀ y, |symDiff v ρ ρ' a a' y| ≤ Cf / 2 * δ := by
      intro y
      rw [symDiff_eq (pos y).ne' (pos' y).ne']
      have h1 : |1 / den v ρ a y| ≤ 2 := by
        rw [abs_of_pos (one_div_pos.2 (pos y)), div_le_iff₀ (pos y)]
        linarith [(low y).2]
      have h2 : |(den v ρ a y - den v ρ' a' y) / (den v ρ a y * den v ρ' a' y)| ≤ 2 * K / κ * δ := by
        rw [abs_div, abs_of_pos (mul_pos (pos y) (pos' y)), div_le_iff₀ (mul_pos (pos y) (pos' y))]
        refine (hE y).trans ?_
        have e : 2 * K / κ * δ * (κ * (1 + ‖y‖ ^ 2) * (1 / 2)) = K * δ * (1 + ‖y‖ ^ 2) := by field_simp
        rw [← e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (low y).1 (low' y).2 (by norm_num) (pos y).le) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul hsq h1 (abs_nonneg _) (by positivity))
        (mul_le_mul hρ' h2 (abs_nonneg _) (by norm_num))).trans_eq ?_
      rw [hCf]
      ring
    refine (abs_sub _ _).trans ((add_le_add (bd _) (bd _)).trans ?_)
    have h1 : Cf * δ ≤ Cf * δ * ‖h‖ := le_mul_of_one_le_right (mul_nonneg Cf0 δ0) hh.le
    have h2 : 0 ≤ Cn * δ * ‖h‖ := mul_nonneg (mul_nonneg Cn0 δ0) (norm_nonneg h)
    linarith
  · set N := 1 + ‖x‖ ^ 2 with hN
    have N1 : 1 ≤ N := le_add_of_nonneg_right (sq_nonneg _)
    have hNy : N ≤ 3 * (1 + ‖x + h‖ ^ 2) := by
      have h1 : ‖x‖ ≤ ‖x + h‖ + 1 := by
        have h2 := norm_sub_le (x + h) h
        rw [add_sub_cancel_right] at h2
        linarith
      nlinarith [norm_nonneg x, norm_nonneg (x + h), sq_nonneg (‖x + h‖ - 1 / 2)]
    have lx : ∀ (b : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ), κ * (1 + ‖x‖ ^ 2) ≤ den v s b x → μ * N ≤ den v s b x := by
      intro b s hb
      refine le_trans ?_ hb
      exact mul_le_mul_of_nonneg_right (by rw [hμ]; linarith) (by positivity)
    have ly : ∀ (b : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ), κ * (1 + ‖x + h‖ ^ 2) ≤ den v s b (x + h) →
        μ * N ≤ den v s b (x + h) := by
      intro b s hb
      refine le_trans ?_ hb
      have := mul_le_mul_of_nonneg_left hNy μ0.le
      have e : μ * (3 * (1 + ‖x + h‖ ^ 2)) = κ * (1 + ‖x + h‖ ^ 2) := by rw [hμ]; ring
      linarith
    have dD : ∀ (b : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ), entrySum b ≤ 9 →
        |den v s b (x + h) - den v s b x| ≤ 18 * N * ‖h‖ := by
      intro b s hb
      have e : den v s b (x + h) - den v s b x =
          (x + h).ofLp ⬝ᵥ (b *ᵥ (x + h).ofLp) - x.ofLp ⬝ᵥ (b *ᵥ x.ofLp) := by
        unfold den
        ring
      rw [e]
      refine (abs_quad_add_sub_le b x h hh).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
    have hb : entrySum (a - a') ≤ δ := le_add_of_nonneg_left (abs_nonneg _)
    have dE : |(den v ρ a (x + h) - den v ρ' a' (x + h)) - (den v ρ a x - den v ρ' a' x)| ≤ 18 * δ * N * ‖h‖ := by
      have e : (den v ρ a (x + h) - den v ρ' a' (x + h)) - (den v ρ a x - den v ρ' a' x) =
          (x + h).ofLp ⬝ᵥ ((a - a') *ᵥ (x + h).ofLp) - x.ofLp ⬝ᵥ ((a - a') *ᵥ x.ofLp) := by
        rw [den_sub_eq, den_sub_eq]
        ring
      rw [e]
      refine (abs_quad_add_sub_le (a - a') x h hh).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
    have hD₀ := lx a ρ (low x).1
    have hD₁ := ly a ρ (low (x + h)).1
    have hF₀ := lx a' ρ' (low' x).1
    have hF₁ := ly a' ρ' (low' (x + h)).1
    have hDa := dD a ρ (entrySum_le hc0 ha)
    have hDa' := dD a' ρ' (entrySum_le hc0 ha')
    have h2 := abs_quot_sub_le (L := 18) (K := K) (δ := δ) μ0 N1 K0.le (by norm_num) δ0 (norm_nonneg h)
      hD₀ hD₁ hF₀ hF₁ (hE x) dE hDa hDa'
    have h1 : |1 / den v ρ a (x + h) - 1 / den v ρ a x| ≤ 18 / μ ^ 2 * ‖h‖ := by
      have pp := mul_pos (pos (x + h)) (pos x)
      rw [div_sub_div _ _ (pos (x + h)).ne' (pos x).ne', one_mul, mul_one, abs_div, abs_of_pos pp, div_le_iff₀ pp,
        abs_sub_comm]
      refine hDa.trans ?_
      have e : 18 / μ ^ 2 * ‖h‖ * (μ * N * (μ * N)) = 18 * N * ‖h‖ * N := by field_simp
      have : 18 * N * ‖h‖ ≤ 18 / μ ^ 2 * ‖h‖ * (μ * N * (μ * N)) := by
        rw [e]
        exact le_mul_of_one_le_right (by positivity) N1
      refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul hD₁ hD₀ ?_ (pos _).le) (by positivity))
      positivity
    rw [symDiff_eq (pos _).ne' (pos' _).ne', symDiff_eq (pos _).ne' (pos' _).ne']
    have key : ∀ p q r s w z : ℝ, p * q - w * r - (p * s - w * z) = p * (q - s) - w * (r - z) := by
      intros
      ring
    rw [key]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hsq h1 (abs_nonneg _) (by positivity))
      (mul_le_mul hρ' h2 (abs_nonneg _) (by norm_num))).trans ?_
    have h3 : 0 ≤ Cf * δ * ‖h‖ := mul_nonneg (mul_nonneg Cf0 δ0) (norm_nonneg h)
    have e : 4 * δ * (18 / μ ^ 2 * ‖h‖) + 4 * ((18 / μ ^ 2 + 2 * (K * 18) / μ ^ 3) * δ * ‖h‖) = Cn * δ * ‖h‖ := by
      rw [hCn]
      ring
    rw [e]
    linarith

/-! ### The point values on the seven frequencies -/

private lemma freq_dot_le (k : Fin 7) : (packetFrequency k).ofLp ⬝ᵥ (packetFrequency k).ofLp ≤ 2 := by
  fin_cases k <;> simp [packetFrequency, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The explicit inverse of the point values: the entries of `a - a'` are combinations of the differences of the
quadratic forms at the seven frequencies. -/
private lemma entry_le_of_freq {b : Matrix (Fin 3) (Fin 3) ℝ} (hb : b.IsSymm) {B : ℝ}
    (h : ∀ k : Fin 7, |(packetFrequency k).ofLp ⬝ᵥ (b *ᵥ (packetFrequency k).ofLp)| ≤ B) (i j : Fin 3) :
    |b i j| ≤ 2 * B := by
  have q : ∀ i : Fin 3, |b i i| ≤ B := by
    intro i
    fin_cases i
    · simpa [packetFrequency] using h 1
    · simpa [packetFrequency] using h 2
    · simpa [packetFrequency] using h 3
  have off : ∀ (i j : Fin 3),
      |(Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) ⬝ᵥ (b *ᵥ (Pi.single i 1 + Pi.single j 1))| ≤ B →
      |b i j| ≤ 2 * B := by
    intro i j hij
    have hsym : b j i = b i j := hb.apply i j
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one, single_dotProduct,
      Matrix.col_apply, one_mul, hsym] at hij
    have h1 := abs_le.1 (q i)
    have h2 := abs_le.1 (q j)
    have h3 := abs_le.1 hij
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have o01 : |b 0 1| ≤ 2 * B := off 0 1 (by simpa [packetFrequency] using h 4)
  have o02 : |b 0 2| ≤ 2 * B := off 0 2 (by simpa [packetFrequency] using h 5)
  have o12 : |b 1 2| ≤ 2 * B := off 1 2 (by simpa [packetFrequency] using h 6)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have d : ∀ i : Fin 3, |b i i| ≤ 2 * B := fun i => (q i).trans (by linarith)
  have s : ∀ i j : Fin 3, b j i = b i j := fun i j => hb.apply i j
  fin_cases i <;> fin_cases j
  · exact d 0
  · exact o01
  · exact o02
  · exact (congrArg abs (s 0 1)).le.trans o01
  · exact d 1
  · exact o12
  · exact (congrArg abs (s 0 2)).le.trans o02
  · exact (congrArg abs (s 1 2)).le.trans o12
  · exact d 2

/-- The quantitative inverse of the point values (17.22). -/
private lemma points (cstar v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, v₀ ≤ v → v ≤ 1 → ∀ (ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ),
      InCoeffRange cstar ρ a → InCoeffRange cstar ρ' a' → 0 < cstar → ∀ M : ℝ,
        (∀ k : Fin 7, |symDiff v ρ ρ' a a' (packetFrequency k)| ≤ M) → dist₁ ρ ρ' a a' ≤ C * M := by
  set m : ℝ := 1 / 4 / (1 + 2 / v₀) with hm
  have m0 : 0 < m := by positivity
  set K : ℝ := 4 / m / v₀ + 4 / m ^ 2 + 1 / v₀ / v₀ with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨1 / v₀ + 9 * (2 * K), by positivity, fun v hv hv1 ρ ρ' a a' ha ha' hc M hM => ?_⟩
  have v0 : 0 < v := hv₀.trans_le hv
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have den_pos : ∀ (s : ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ), InCoeffRange cstar s b → ∀ k : Fin 7,
      0 < den v s b (packetFrequency k) ∧ den v s b (packetFrequency k) ≤ 1 + 2 / v₀ := by
    intro s b hb k
    have h0 : 0 ≤ (packetFrequency k).ofLp ⬝ᵥ (packetFrequency k).ofLp :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h1 := hb.2.2.2 (packetFrequency k).ofLp
    have h2 : 0 ≤ (packetFrequency k).ofLp ⬝ᵥ (b *ᵥ (packetFrequency k).ofLp) :=
      (mul_nonneg (by positivity) h0).trans h1.1
    have h3 : 0 < s / v := div_pos (lt_of_lt_of_le (by norm_num) hb.1) v0
    have h4 : s / v ≤ 2 / v₀ := div_le_div₀ (by norm_num) hb.2.1 hv₀ hv
    unfold den
    constructor
    · linarith
    · linarith [h1.2, freq_dot_le k]
  have value : ∀ (s : ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ), InCoeffRange cstar s b → ∀ k : Fin 7,
      m ≤ responseSymbol v s b (packetFrequency k) ∧
      (packetFrequency k).ofLp ⬝ᵥ (b *ᵥ (packetFrequency k).ofLp) =
        s ^ 2 / responseSymbol v s b (packetFrequency k) - s / v := by
    intro s b hb k
    obtain ⟨p, u⟩ := den_pos s b hb k
    have s0 : 0 < s := lt_of_lt_of_le (by norm_num) hb.1
    rw [responseSymbol_eq]
    constructor
    · exact div_le_div₀ (sq_nonneg _) (by nlinarith [hb.1]) p u
    · rw [div_div_cancel₀ (pow_ne_zero 2 s0.ne'), den]
      ring
  have zero : ∀ (s : ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ), InCoeffRange cstar s b →
      responseSymbol v s b (packetFrequency 0) = s * v := by
    intro s b hb
    have s0 : 0 < s := lt_of_lt_of_le (by norm_num) hb.1
    have e : (packetFrequency 0).ofLp = 0 := by simp [packetFrequency]
    rw [responseSymbol, e, zero_dotProduct, zero_add]
    field_simp
  have hρ : |ρ - ρ'| ≤ M / v₀ := by
    have h := hM 0
    rw [symDiff, zero ρ a ha, zero ρ' a' ha', ← sub_mul, abs_mul, abs_of_pos v0] at h
    rw [le_div_iff₀ hv₀]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans h
  have hq : ∀ k : Fin 7, |(packetFrequency k).ofLp ⬝ᵥ ((a - a') *ᵥ (packetFrequency k).ofLp)| ≤ K * M := by
    intro k
    obtain ⟨l, e⟩ := value ρ a ha k
    obtain ⟨l', e'⟩ := value ρ' a' ha' k
    have hw := hM k
    rw [symDiff] at hw
    rw [Matrix.sub_mulVec, dotProduct_sub, e, e']
    set w := responseSymbol v ρ a (packetFrequency k)
    set w' := responseSymbol v ρ' a' (packetFrequency k)
    have w0 : 0 < w := m0.trans_le l
    have w0' : 0 < w' := m0.trans_le l'
    have split : ρ ^ 2 / w - ρ / v - (ρ' ^ 2 / w' - ρ' / v) =
        (ρ ^ 2 - ρ' ^ 2) / w - ρ' ^ 2 * (w - w') / (w * w') - (ρ - ρ') / v := by
      field_simp
      ring
    have h1 : |(ρ ^ 2 - ρ' ^ 2) / w| ≤ 4 / m / v₀ * M := by
      rw [abs_div, abs_of_pos w0]
      have h := (abs_sq_sub_le ha.1 ha.2.1 ha'.1 ha'.2.1).trans (mul_le_mul_of_nonneg_left hρ (by norm_num))
      refine (div_le_div₀ (by positivity) h m0 l).trans_eq ?_
      ring
    have h2 : |ρ' ^ 2 * (w - w') / (w * w')| ≤ 4 / m ^ 2 * M := by
      rw [abs_div, abs_of_pos (mul_pos w0 w0'), abs_mul, abs_of_nonneg (sq_nonneg ρ')]
      have h : ρ' ^ 2 ≤ 4 := by nlinarith [ha'.1, ha'.2.1]
      refine (div_le_div₀ (by positivity) (mul_le_mul h hw (abs_nonneg _) (by norm_num)) (pow_pos m0 2)
        (by rw [sq]; exact mul_le_mul l l' m0.le w0.le)).trans_eq ?_
      ring
    have h3 : |(ρ - ρ') / v| ≤ 1 / v₀ / v₀ * M := by
      rw [abs_div, abs_of_pos v0]
      refine (div_le_div₀ (by positivity) hρ hv₀ hv).trans_eq ?_
      ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans_eq ?_)
    rw [hK]
    ring
  have hsym : (a - a').IsSymm := ha.2.2.1.sub ha'.2.2.1
  have hsum : entrySum (a - a') ≤ 9 * (2 * (K * M)) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry_le_of_freq hsym hq i j).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [dist₁]
  refine (add_le_add hρ hsum).trans_eq ?_
  ring

/-! ### The weight `(2π)^{-3} |f̂₀|²` -/

private lemma weight_facts (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ ∞ f₀)
    (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) (h1 : ∫ x, f₀ x ^ 2 = 1) :
    Integrable (fun ξ => ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2) ∧
    Integrable (fun ξ => ‖ξ‖ * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2) ∧
    (2 * Real.pi) ^ (-3 : ℤ) * ∫ ξ, ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2 = 1 := by
  have hcs : HasCompactSupport f₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport f₀) hs
  have hgc : HasCompactSupport (fun x => (f₀ x : ℂ)) := hcs.comp_left Complex.ofReal_zero
  have hg : ContDiff ℝ ∞ (fun x => (f₀ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  set g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hgc.toSchwartzMap hg with hgdef
  set G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := 𝓕 g with hG
  have p0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have rep : ∀ ξ, fourierR3 (fun x => (f₀ x : ℂ)) ξ = G ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    rw [hG, SchwartzMap.fourier_coe, Real.fourier_eq', fourierR3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e : 2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ξ⟫ = ⟪ξ, x⟫ := by
      rw [real_inner_smul_right, real_inner_comm]
      field_simp
    have gx : g x = (f₀ x : ℂ) := rfl
    simp only [gx, smul_eq_mul, Complex.ofReal_neg, neg_mul, mul_comm Complex.I]
    rw [e]
  simp only [rep]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y, ‖G y‖ ≤ B := ⟨_, fun y => G.norm_le_seminorm ℝ y⟩
  have sq : Integrable (fun y => ‖G y‖ ^ 2) := (G.memLp 2).integrable_norm_pow (by norm_num)
  have mom : Integrable (fun y => ‖y‖ * ‖G y‖ ^ 2) := by
    have h := G.integrable_pow_mul volume 1
    simp only [pow_one] at h
    refine (h.bdd_mul (c := B) G.continuous.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)).congr (Filter.Eventually.of_forall fun y => ?_)
    · rw [norm_norm]
      exact hB y
    · change ‖G y‖ * (‖y‖ * ‖G y‖) = ‖y‖ * ‖G y‖ ^ 2
      ring
  have r0 : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero p0.ne'
  refine ⟨sq.comp_smul r0, ?_, ?_⟩
  · refine ((mom.comp_smul r0).const_mul (2 * Real.pi)).congr (Filter.Eventually.of_forall fun ξ => ?_)
    change 2 * Real.pi * (‖(2 * Real.pi)⁻¹ • ξ‖ * ‖G ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) = ‖ξ‖ * ‖G ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 p0.le)]
    field_simp
  · have pl : ∫ y, ‖G y‖ ^ 2 = 1 := by
      rw [hG, SchwartzMap.integral_norm_sq_fourier, ← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have gx : g x = (f₀ x : ℂ) := rfl
      simp only [gx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖G y‖ ^ 2) p0.le, pl, finrank_euclideanSpace_fin,
      smul_eq_mul, mul_one, zpow_neg]
    exact inv_mul_cancel₀ (pow_ne_zero 3 p0.ne')

/-! ### The lemma -/

private lemma integrable_packet {cstar v ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12)
    (hv : 0 < v) (hv1 : v ≤ 1) (ha : InCoeffRange cstar ρ a) {W : EuclideanSpace ℝ (Fin 3) → ℝ} (hW : Integrable W)
    (ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (fun ξ' => responseSymbol v ρ a (ξ + t • ξ') * W ξ') := by
  have pos : ∀ y, 0 < den v ρ a y := fun y => lt_of_lt_of_le (by norm_num) (den_lower hc0 hc hv hv1 ha y).2
  have cd : Continuous (den v ρ a) := by
    unfold den dotProduct Matrix.mulVec dotProduct
    fun_prop
  have cs : Continuous (fun y => responseSymbol v ρ a y) :=
    (continuous_const.div cd fun y => (pos y).ne').congr fun y => (responseSymbol_eq v ρ a y).symm
  refine hW.bdd_mul (c := 8) (cs.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ' => ?_)
  rw [responseSymbol_eq, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (pos _).le), div_le_iff₀ (pos _)]
  nlinarith [(den_lower hc0 hc hv hv1 ha (ξ + t • ξ')).2, ha.1, ha.2.1]

/-- **Lemma 17.4**. The range of the coefficients (`M12rangeClaim`) is not needed: the pairs are assumed
to lie in it. -/
theorem proof : QD.M12rangeClaim.Stmt → QD.M12Recovery.Stmt := by
  intro _ cstar hc0 hc v₀ hv₀ hv₀1 f₀ hf hs h1
  obtain ⟨hW, hmom, mass⟩ := weight_facts f₀ hf hs h1
  set W := fun ξ => ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2 with hWdef
  set c : ℝ := (2 * Real.pi) ^ (-3 : ℤ) with hcdef
  have c0 : 0 ≤ c := by positivity
  obtain ⟨C₁, C₁0, lip⟩ := symDiff_lipschitz cstar v₀ hc0 hc hv₀ hv₀1
  obtain ⟨C₀, C₀0, inv⟩ := points cstar v₀ hv₀
  set m₁ : ℝ := c * ∫ ξ, ‖ξ‖ * W ξ with hm₁
  have m₁0 : 0 ≤ m₁ := mul_nonneg c0 (integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  set R : ℝ := max 1 (2 * C₀ * C₁ * m₁) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  refine ⟨R, 2 * C₀, R1, fun v hv hv1 ρ ρ' a a' ha ha' => ?_⟩
  have v0 : 0 < v := hv₀.trans_le hv
  have int := fun k : Fin 7 => integrable_packet hc0 hc v0 hv1 ha hW (packetFrequency k) R⁻¹
  have int' := fun k : Fin 7 => integrable_packet hc0 hc v0 hv1 ha' hW (packetFrequency k) R⁻¹
  refine ⟨int, ?_⟩
  set S := ⨆ k : Fin 7, |packetAverage v f₀ R ρ a (packetFrequency k) - packetAverage v f₀ R ρ' a' (packetFrequency k)|
    with hS
  set δ := dist₁ ρ ρ' a a' with hδ
  have δ0 : 0 ≤ δ := add_nonneg (abs_nonneg _) (entrySum_nonneg _)
  have S0 : 0 ≤ S := Real.iSup_nonneg fun _ => abs_nonneg _
  have point : ∀ k : Fin 7, |symDiff v ρ ρ' a a' (packetFrequency k)| ≤ S + C₁ * δ * R⁻¹ * m₁ := by
    intro k
    set ξ := packetFrequency k with hξ
    set g := symDiff v ρ ρ' a a' with hg
    set P := packetAverage v f₀ R ρ a ξ - packetAverage v f₀ R ρ' a' ξ with hP
    have hPS : |P| ≤ S :=
      le_ciSup (f := fun k : Fin 7 => |packetAverage v f₀ R ρ a (packetFrequency k) -
        packetAverage v f₀ R ρ' a' (packetFrequency k)|) (Finite.bddAbove_range _) k
    have ig : Integrable (fun ξ' => g (ξ + R⁻¹ • ξ') * W ξ') :=
      ((int k).sub (int' k)).congr (Filter.Eventually.of_forall fun ξ' => by
        simp only [Pi.sub_apply, hg, symDiff, sub_mul, ← hξ])
    have eP : P = c * ∫ ξ', g (ξ + R⁻¹ • ξ') * W ξ' := by
      have e : (∫ ξ', g (ξ + R⁻¹ • ξ') * W ξ') =
          (∫ ξ', responseSymbol v ρ a (ξ + R⁻¹ • ξ') * W ξ') -
            ∫ ξ', responseSymbol v ρ' a' (ξ + R⁻¹ • ξ') * W ξ' := by
        rw [← integral_sub (int k) (int' k)]
        simp only [hg, symDiff, sub_mul, ← hξ]
      rw [e, mul_sub]
      rfl
    have eg : g ξ = c * ∫ ξ', g ξ * W ξ' := by
      rw [integral_const_mul, mul_left_comm, mass, mul_one]
    have diff : |g ξ - P| ≤ C₁ * δ * R⁻¹ * m₁ := by
      rw [eg, eP, ← mul_sub, ← integral_sub (hW.const_mul _) ig, abs_mul, abs_of_nonneg c0, hm₁, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ c0
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hmom.const_mul _) (Filter.Eventually.of_forall fun ξ' => ?_)
      have W0 : 0 ≤ W ξ' := sq_nonneg _
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg W0, abs_sub_comm, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ W0
      refine (lip v hv hv1 ρ ρ' a a' ha ha' ξ (R⁻¹ • ξ')).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 R0.le), ← hδ]
      ring
    have h := abs_sub_abs_le_abs_sub (g ξ) P
    linarith
  have key := inv v hv hv1 ρ ρ' a a' ha ha' hc0 _ point
  rw [← hδ] at key
  have small : C₀ * (C₁ * δ * R⁻¹ * m₁) ≤ δ / 2 := by
    have h : 2 * C₀ * C₁ * m₁ ≤ R := le_max_right _ _
    have e : C₀ * (C₁ * δ * R⁻¹ * m₁) = 2 * C₀ * C₁ * m₁ / R * (δ / 2) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one R0).2 h)
  have final : δ ≤ 2 * C₀ * S := by
    rw [mul_add] at key
    linarith
  refine le_trans ?_ final
  exact add_le_add le_rfl (matOpNorm_le_entrySum _)

end QD.M12Recovery
