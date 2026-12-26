module

public import QD.Defs.M6.Initial
public import QD.Lib.RealFactors
public import QD.Lib.BoxBounds
public import QD.Lib.BlockDecay
public import QD.Lib.BranchRegularity.Limit

/-!
# The real event at a length `J` for Lemma 14.21

§14.15: Proposition 12.4 gives the real estimate on the grid and the pointwise trace
bound; "the hypotheses of Lemma 14.12 hold as in Lemma 14.16" (the same-sign comparison and Lemma 5.13 give (14.11), since the
trace bound controls `‖T - Id‖`). The kernel and factor bounds are in
`QD.Lib.RealFactors`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Base

open QD.Lib.RealFactors QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Proposition 12.4 at a real energy, as a property of the input `H` at the time `s_J`.
-/
def GoodReal (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) (E : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H ∧
    ∀ g : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g →
      (∀ x, ‖g x - mscBoundary E‖ ≤ μ) ∧
      (∀ i : Fin 3, displacementError (tauOf J) 0 i
          (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ)
          (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) < 1 / 5) ∧
      ∀ x y, matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x y) ≤ J ^ (ν₀ / 2) * profile Cpr q₀ J x.1 y.1

/-- **The real event of Lemma 14.12** from the conclusions of Proposition 12.4 (proof of Lemma 14.16, proof of Lemma 14.21).
-/
lemma realEvent (hMR : QD.M1Recover.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA : A < 2) :
    ∃ c₀ Cr : ℝ, 0 < c₀ ∧ 0 < Cr ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢 : Finpartition Λ) (n : ℕ) (E Cpr ν₀ Cemp q₀ J μ ε : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      |E| ≤ A → 0 ≤ μ → μ * (1 + (√(4 - A ^ 2) / 2)⁻¹) ≤ c₀ → Cr * (μ * (1 + (√(4 - A ^ 2) / 2)⁻¹)) ≤ 1 →
      μ * (1 + (√(4 - A ^ 2) / 2)⁻¹) ≤ 1 / 2 → μ * (16 / (4 - A ^ 2)) ≤ 1 / 2 → μ * (1 + (√(4 - A ^ 2) / 2)⁻¹) ≤ ε →
      1 ≤ J → J ^ ν₀ ≤ J → 2 / (√(4 - A ^ 2) / 2) ≤ J → J ≤ n →
      GoodReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 E H →
      ∃ g : Λ → ℂ,
        H.IsHermitian ∧ IsRangeOne H ∧ IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g ∧
        matOpNorm H ≤ J ∧ matOpNorm (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) ≤ J ^ (3 : ℝ) ∧
        (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ (1 : ℝ)) ∧
        FactorBounds (walkMatrix c Λ) (tauOf J) (7 + 40 / (4 - A ^ 2)) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) ∧
        (relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
            (realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g
              (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
              realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)).toReal +
          matOpNorm (realT (cellAverage 𝒢) (timeOf J) E g - 1) ≤ ε ∧
        relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
            (realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g
              (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
              realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≠ ⊤ := by
  obtain ⟨c₀, Cr, hc₀, hCr, hrec⟩ := recover_branch hMR hc0 hc12 hA
  refine ⟨c₀, Cr, hc₀, hCr, fun Λ hbox c hc hdeg M 𝒢 n E Cpr ν₀ Cemp q₀ J μ ε H hE hμ0 hθc hθC hθ2 hμb hθε hJ1 hJν hJv
    hJn hG => ?_⟩
  obtain ⟨⟨hHerm, hRange, g, hbr, hcrude, -, hsame, hfac, hrel, hrms, -⟩, hExtra⟩ := hG
  obtain ⟨htr, -, -⟩ := hExtra g hbr
  obtain ⟨hv0, hv, hE4⟩ := msc_im_lower hE hA
  set v₀ := √(4 - A ^ 2) / 2 with hv₀
  set θ := μ * (1 + v₀⁻¹) with hθ
  have hθμ : θ = μ + μ / v₀ := by rw [hθ, mul_add, mul_one, div_eq_mul_inv]
  have hμv : 0 ≤ μ / v₀ := div_nonneg hμ0 hv0.le
  have hμv2 : μ / v₀ ≤ 1 / 2 := by linarith
  have hμv0 : μ ≤ v₀ / 2 := by
    rw [div_le_iff₀ hv0] at hμv2
    linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hJ0 : 0 < J := by linarith
  set τ := tauOf J with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hsτ : 1 - timeOf J = τ := sub_sub_cancel 1 _
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J < 1 := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set S := walkMatrix c Λ with hSdef
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc' hdeg
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hGdef
  set 𝒬 := cellAverage 𝒢 with h𝒬
  set T := realT 𝒬 (timeOf J) E g with hTdef
  have hTn : ‖T - 1‖ ≤ μ / v₀ := norm_realT_sub_one_le 𝒢 hs1 hE hA hμ0 hrms
  have hTn1 : ‖T - 1‖ < 1 := by linarith
  have hUr : realU S 𝒬 (timeOf J) E g = refU S τ T := by
    rw [← hsτ]
    exact realU_eq_refU hc' hdeg 𝒢 hs1 hTn1
  have hCr' : realC S 𝒬 (timeOf J) E g G = comparisonC T (transfer S τ (twoRes G Gᴴ)) := by
    rw [realC, ← hTdef, hsτ]
  have hrel' : relNorm (realU S 𝒬 (timeOf J) E g) (realC S 𝒬 (timeOf J) E g G - realU S 𝒬 (timeOf J) E g) ≤
      ENNReal.ofReal μ := by
    rw [hUr, hCr']
    exact hrel
  -- the traces
  have him : ∀ x, v₀ / 2 ≤ (g x).im := by
    intro x
    have h1 : |(g x).im - (mscBoundary E).im| ≤ μ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (htr x)
    have h2 := (abs_le.1 h1).1
    linarith
  have hSg : ∀ x, v₀ / 2 ≤ (S *ᵥ fun y => (g y).im) x := by
    intro x
    have h1 : ∑ y, S x y * (v₀ / 2) ≤ (S *ᵥ fun y => (g y).im) x :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (him y) (QD.Lib.Walk.walkMatrix_nonneg hc' hdeg x y)
    rwa [← Finset.sum_mul, hSdef, QD.Lib.Walk.walkMatrix_row_sum, one_mul, ← hSdef] at h1
  have h2v : 2 / v₀ ≤ (n : ℝ) := hJv.trans hJn
  have himn : ∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) := by
    intro x
    have h1 : 0 < v₀ / 2 := by linarith
    refine ⟨h1.trans_le (him x), ?_⟩
    rw [Real.rpow_one]
    refine (inv_anti₀ h1 (him x)).trans ?_
    rwa [inv_div]
  have hGn : ‖G‖ ≤ J ^ (3 : ℝ) := by
    have hδ : 0 < τ * (v₀ / 2) := mul_pos hτ (by linarith)
    have h := QD.Lib.BlockDecay.norm_shifted_le hHerm S (timeOf J) (E : ℂ) g hbr.2.1.1 hδ (fun x => by
      rw [Complex.ofReal_im, zero_add, hsτ]
      exact mul_le_mul_of_nonneg_left (hSg x) hτ.le)
    refine h.trans ?_
    have hτJ : τ⁻¹ = J ^ (2 : ℕ) := by
      rw [hτdef, tauOf, Real.rpow_neg hJ0.le, inv_inv, ← Real.rpow_natCast J 2, Nat.cast_ofNat]
    have e : (τ * (v₀ / 2))⁻¹ = J ^ (2 : ℕ) * (2 / v₀) := by rw [mul_inv, hτJ, inv_div]
    rw [e, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ J 2]
    exact mul_le_mul_of_nonneg_left hJv (pow_nonneg hJ0.le 2)
  -- Lemma 5.13 and the factor bounds
  have hrec' := hrec Λ hbox c hc hdeg M 𝒢 E (timeOf J) μ (μ / v₀) H g
  dsimp only at hrec'
  rw [← hSdef, ← hGdef, ← h𝒬, ← hTdef, hsτ] at hrec'
  obtain ⟨hK, hFE⟩ := hrec' hE hs0 hs1 hHerm hbr (fun x => (himn x).1) hfac hrel hTn hμ0 hμv (by rw [← hθμ]; exact hθc)
  have hCθ : Cr * (μ + μ / v₀) ≤ 1 := by rwa [← hθμ]
  have hpp : (1 - timeOf J) *
      ‖twoRes G G - walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ μ := by
    have h := hsame
    rw [distSame, add_zero, matOpNorm_eq_norm] at h
    rw [hsτ]
    exact h
  have hbru : IsUnit (1 - ((1 - timeOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) := hbr.2.2.2
  have hfb := factor_bounds (T := T) (Xp := twoRes G Gᴴ) (Xpp := twoRes G G) hc' hdeg hE hA hs0 hs1
    (hTn.trans hμv2) (by rw [hsτ]; exact hfac) (by rw [hsτ]; exact hK.trans hCθ) (by rw [hsτ]; exact hFE.trans hCθ)
    hpp hbru hμb (by linarith)
  rw [hsτ] at hfb
  refine ⟨g, hHerm, hRange, hbr, ?_, ?_, himn, hfb, ?_, ?_⟩
  · exact hcrude.1.trans hJν
  · rw [matOpNorm_eq_norm]
    exact hGn
  · have h1 := ENNReal.toReal_le_of_le_ofReal hμ0 hrel'
    rw [matOpNorm_eq_norm]
    linarith
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrel'

end QD.M9Base
