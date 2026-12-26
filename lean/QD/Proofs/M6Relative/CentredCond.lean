module

public import QD.Lib.Eigenbasis
public import QD.Proofs.M6Relative.CentredCoeff
public import QD.Proofs.M6Relative.CentredDiag
public import QD.Proofs.M6Relative.CentredStep5
public import QD.Proofs.M6Relative.RealCond

/-!
# Lemma 10.7, Step 1 for `C°`: the closed conditions and the box bounds at a live time (proof of Lemma 10.7)

"Hence (10.21) gives (10.29) for `h₀⁻²𝒴`. For `T` it follows from the first line of (10.20), since its
variations are diagonal and `τ'/(η + τ' Im m) ≤ C`. In (10.27) and (10.28) every occurrence of `𝒴` has a factor
`τ' ≤ h₀⁻²`. All undifferentiated factors are bounded."

The box bounds of `C°_{τ'}` (`circ_box_bounds`) read, at a time up to the exit time, the distance
`(1 - t + η)‖X⁺ - K⁺_t‖ ≤ ε` (in `matrixCond`), the bounds of `M6EntriesClaim` per site and per set of roots (`realCond`), and
the
closeness `|g - m| ≤ ε` of the basic conditions. `circCond` is the closed set `matrixCond ∩ realCond` (`isClosed_circCond`);
nothing else specific to `C°` is read. The closeness gives the distance of `T`'s variable `v = Im g` from `v_* = Im m`
(`circ_diag_dist`). In the scaled form `Q_b ≤ Au`, `d₁ ≤ Au²`, `σ₂ ≤ AHu`, `d₂ ≤ AHu²` (`H = h²`, `u = h/M`), the noise of
`C°_{τ'}` over a box is at most `4β²(c⁻¹ + 64)A·u` and its drift at most `(4β²(c⁻¹ + 64 + 384A)A + 3β(c⁻¹ + 64)²A²)u²`,
`β = 301 + c⁻¹` (`circ_box_scaled`): these are the variance `a` and the drift `d` of the generic run. On the solution the
process `circAt` of the run is `circData` at the horizon (`circAt_eq`), the form read by the mesh step (`circ_mesh`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path QD.Lib.Coeff QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions read by the box bounds of `C°_{τ'}` on the unknowns `(t, v, g, G, J)`. -/
def circCond (S : Matrix Λ Λ ℝ) (η : ℝ) (m : ℂ) (T ε K : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  matrixCond S η m T ε K len ∩ realCond S T K len

/-- The conditions of `C°` form a closed set. -/
lemma isClosed_circCond (S : Matrix Λ Λ ℝ) (hS : ‖cplx S‖ ≤ 1) (η : ℝ) (m : ℂ) (T ε K : ℝ) (len : ℝ → ℝ)
    (hlen : Continuous len) (hT : T < ‖walkLambda m (conj m)‖) :
    IsClosed (circCond (M := M) S η m T ε K len) :=
  (isClosed_matrixCond S hS η m T ε K len hlen hT).inter (isClosed_realCond S T K len hlen)

/-- The distance of `v = Im g` from `v_* = Im m`, from the closeness `|g - m| ≤ ε`. -/
lemma circ_diag_dist {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hsol : ∀ x, g x = siteTrace G x) {z : ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ x, ‖g x - mscOf z‖ ≤ ε) {Q : Matrix Λ Λ ℂ} (hQ : ‖Q‖ ≤ 1) :
    ‖Matrix.diagonal (fun x => traceGap (siteTraces G) (siteTraces Gᴴ) x - pairStar z) * Q‖ ≤ ε := by
  have h1 : siteTraces G = g := funext fun x => (hsol x).symm
  have e : ∀ x, traceGap (siteTraces G) (siteTraces Gᴴ) x - pairStar z =
      (((g x - mscOf z).im : ℝ) : ℂ) := by
    intro x
    rw [← vStarPair_conj, Lib.siteTraces_conjTranspose, h1]
    unfold traceGap pairStar vStarPair mscOf
    simp only [Pi.star_apply, map_sub, Complex.star_def]
    ring
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hQ).trans ?_)
  refine Lib.norm_diagonal_le hε fun x => ?_
  rw [e x, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (hg x)

/-- **(10.29) for `C°_{τ'}` over a box, scaled**: with `Q_b ≤ Au`, `d₁ ≤ Au²`, `σ₂ ≤ AHu`, `d₂ ≤ AHu²`. -/
lemma circ_box_scaled {S Q₀ : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hSn : ‖cplx S‖ ≤ 1) (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1) (hQn : ‖cplx Q₀‖ ≤ 1)
    (hQt : (cplx Q₀)ᵀ = cplx Q₀) {t s' H ε c : ℝ} (hts : t ≤ s') (hs1 : s' ≤ 1) (hH : 0 ≤ H)
    (hδH : (s' - t) * H ≤ 3 / 4) (hτH : (1 - s') * H ≤ 1) (hε : ε ≤ 1 / 256) (hc : 0 < c) (hεc : ε ≤ c)
    {Δ vStar : ℂ} (hΔ : 0 ≤ Δ.re) (hv : c ≤ vStar.re) (hv1 : ‖vStar‖ ≤ 1)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H) (hX : ‖twoRes G Gᴴ - K‖ ≤ ε * H)
    (hdist : ‖Matrix.diagonal (fun x => traceGap (siteTraces G) (siteTraces Gᴴ) x - vStar) * cplx Q₀‖ ≤ ε)
    {𝒮 : Finset (Root Λ)} {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u)
    (htr : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ (A * u) ^ 2)
    (hvd : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ A * u ^ 2)
    (hN : √(familyVariance (fun ι : CubeDirection Λ M => if ι.root ∈ 𝒮 then pairNoise S t G Gᴴ ι else 0)) ≤
      A * H * u)
    (hD : ‖∑ r ∈ 𝒮, pairRootDrift S t G Gᴴ r‖ ≤ A * H * u ^ 2) :
    cnorm (onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G Gᴴ)) ≤
        4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64) * A) * u ∧
      ‖∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G Gᴴ b‖ ≤
        (4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64 + 384 * A) * A) + 3 * (301 + c⁻¹) * ((c⁻¹ + 64) * A) ^ 2) * u ^ 2 := by
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hAu : 0 ≤ A * u := mul_nonneg hA hu
  obtain ⟨h1, h2⟩ := circ_box_bounds hS0 hsymm hSn hQ0 hQrow hQn hQt hts hs1 hH hδH hτH hε hc hεc hΔ hv hv1 hK hX
    hdist hAu htr (mul_nonneg hA (sq_nonneg u)) hvd hN hD
  have hτ0 : 0 ≤ (1 - s') * H := mul_nonneg (sub_nonneg.2 hs1) hH
  have hδ0 : 0 ≤ (s' - t) * H := mul_nonneg (sub_nonneg.2 hts) hH
  have hσ : c⁻¹ * (A * u) + (1 - s') * (64 * (A * H * u)) ≤ (c⁻¹ + 64) * A * u := by
    have e : (1 - s') * (64 * (A * H * u)) = 64 * (A * u) * ((1 - s') * H) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hτH (by positivity : 0 ≤ 64 * (A * u))
    nlinarith
  have hσ0 : 0 ≤ c⁻¹ * (A * u) + (1 - s') * (64 * (A * H * u)) :=
    add_nonneg (mul_nonneg hc1 hAu) (mul_nonneg (sub_nonneg.2 hs1) (by positivity))
  have hδ : c⁻¹ * (A * u ^ 2) + (1 - s') * (64 * (A * H * u ^ 2 + (s' - t) * (8 * (A * H * u) ^ 2))) ≤
      (c⁻¹ + 64 + 384 * A) * A * u ^ 2 := by
    have e : (1 - s') * (64 * (A * H * u ^ 2 + (s' - t) * (8 * (A * H * u) ^ 2))) =
        64 * (A * u ^ 2) * ((1 - s') * H) + 512 * (A ^ 2 * u ^ 2) * (((1 - s') * H) * ((s' - t) * H)) := by ring
    rw [e]
    have hp : ((1 - s') * H) * ((s' - t) * H) ≤ 1 * (3 / 4) := mul_le_mul hτH hδH hδ0 zero_le_one
    have k1 := mul_le_mul_of_nonneg_left hτH (by positivity : 0 ≤ 64 * (A * u ^ 2))
    have k2 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 512 * (A ^ 2 * u ^ 2))
    nlinarith
  have hβ : 0 ≤ 301 + c⁻¹ := by linarith
  refine ⟨h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hσ (by positivity)) (by ring)), h2.trans ?_⟩
  have k1 := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 4 * (301 + c⁻¹) ^ 2)
  have k2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 hσ 2) (by positivity : 0 ≤ 3 * (301 + c⁻¹))
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  ring

/-- On the solution, the process `circAt` of the run is `circData` of the data at `t`, at the horizon `s'`. -/
lemma circAt_eq (cd : Cond) (𝒢 : Finpartition Λ) (z : ℂ) (s' : ℝ) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (gs : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω)
    (hg : ∀ x, gs t ω x = siteTrace (pathG (walkMatrix cd Λ) W z gs t ω) x) :
    circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs t ω =
      Matrix.of.symm (circData cd Λ 𝒢 z t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s') := by
  unfold circAt pathG
  rw [contPoint_eq _ _ _ _ _ _ hg]
  rfl

end QD.M6Relative
