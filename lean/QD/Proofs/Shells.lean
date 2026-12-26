module

public import QD.Statements.M14.Shells
public import QD.Proofs.Shells.Gram
public import QD.Proofs.Shells.Retained

/-!
# Proposition 19.3: the shell identity and the retained mass (Proposition 19.3)

Inputs: `M14SplitClaim` (the splitting identity) and `UnboundedSpectral.BorelCalculusAlgebra`
(multiplicativity and conjugation of the calculus, used at the proof of Proposition 19.3).

* `Shells/Calculus.lean`, `Shells/Forms.lean`: windowed bounded Borel functions; the density of the shell bounds (ii).
* `Shells/Identity.lean`: (a).
* `Shells/Outward.lean`, `Shells/Retained.lean`: Step 2.
* `Shells/Gram.lean` and this file: Steps 3 and 4.

The paper's `L²(χ² dθ)` triangle inequality of Step 3 is used in the squared form
`⟨p, Yp⟩ ≥ ⟨q, Yq⟩/2 - ⟨r, Yr⟩` for `p = q + r`, which gives the same constants.
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

namespace QD.Shells

open QD.Lib.WindowCalc

open QD.Lib.L1Shells

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ K j₁ j₂ : ℝ}

/-- `⟨q, Zq⟩ ≤ 2⟨p, Zp⟩ + 2⟨p - q, Z(p - q)⟩` for positive semidefinite `Z`. -/
lemma form_split {ι : Type*} [Fintype ι] {Z : Matrix ι ι ℂ} (hZ : Z.PosSemidef) (q r : ι → ℂ) :
    (star q ⬝ᵥ (Z *ᵥ q)).re ≤
      2 * (star (q + r) ⬝ᵥ (Z *ᵥ (q + r))).re + 2 * (star r ⬝ᵥ (Z *ᵥ r)).re := by
  have h := (Complex.nonneg_iff.1 (hZ.dotProduct_mulVec_nonneg (q + (2 : ℂ) • r))).1
  have e : star (q + (2 : ℂ) • r) ⬝ᵥ (Z *ᵥ (q + (2 : ℂ) • r)) =
      2 * (star (q + r) ⬝ᵥ (Z *ᵥ (q + r))) + 2 * (star r ⬝ᵥ (Z *ᵥ r)) - star q ⬝ᵥ (Z *ᵥ q) := by
    simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, star_ofNat]
    ring
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => Complex.re_ofReal_mul 2 z
  rw [e, Complex.sub_re, Complex.add_re, h2, h2] at h
  linarith only [h]

lemma form_le_matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ) (w : ι → ℂ) :
    (star w ⬝ᵥ (Z *ᵥ w)).re ≤ matOpNorm Z * vecNorm2 w ^ 2 := by
  have e : star w ⬝ᵥ (Z *ᵥ w) = ⟪WithLp.toLp 2 w, WithLp.toLp 2 (Z *ᵥ w)⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [e]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [← vecNorm2_eq_norm, ← vecNorm2_eq_norm, sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (vecNorm2_mulVec_le _ _) (vecNorm2_nonneg _)

/-- The lower bound (iii) of the shell bounds, on vectors of `∂𝖢`. -/
lemma lower_shellLoad {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) {s : ℝ} (hs : s ∈ Set.Icc j₁ j₂)
    (u : shellSet x₀ l × Fin M → ℂ) :
    K⁻¹ * vecNorm2 u ^ 2 ≤
      (star (shellLoad H x₀ l *ᵥ u) ⬝ᵥ (Y s *ᵥ (shellLoad H x₀ l *ᵥ u))).re := by
  have h := (Complex.nonneg_iff.1 ((hY.2.2 s hs).dotProduct_mulVec_nonneg u)).1
  have e1 : star u ⬝ᵥ (((shellLoad H x₀ l)ᴴ * Y s * shellLoad H x₀ l) *ᵥ u) =
      star (shellLoad H x₀ l *ᵥ u) ⬝ᵥ (Y s *ᵥ (shellLoad H x₀ l *ᵥ u)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have e2 : star u ⬝ᵥ u = ((vecNorm2 u ^ 2 : ℝ) : ℂ) := by
    rw [vecNorm2_sq]
    push_cast
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul (u p)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, e1, e2,
    Complex.sub_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  linarith only [h]

/-- The mass retained by the filter, by (a) with `f = χ` and `g = 1` (proof of Proposition 19.3). -/
lemma mass_eq (h14 : QD.M14SplitClaim.Stmt) (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hH : IsShellSetting H) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) (hA : IsUnit (ballMatrix H x₀ l (E : ℂ))) (hδ : 0 < δ)
    (hj1 : j₁ ≤ E - δ) (hj2 : E + δ ≤ j₂) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) :
    IntegrableOn (fun θ => χ θ ^ 2 * (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ
        (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)).re) (Set.Icc (-1) 1) ∧
      filterMass Φ χ E δ ψ = δ / Real.pi * ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 *
        (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)).re := by
  set f : ℝ → ℂ := fun θ => (χ θ : ℂ) with hf
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (((subset_tsupport χ).trans hsupp).trans Set.Ioo_subset_Icc_self)
  have hfb : BddBorel f := by
    obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hcs
    exact ⟨Complex.measurable_ofReal.comp hχ.measurable, C, fun s => (Complex.norm_real _).trans_le (hC s)⟩
  have hzero : ∀ θ, θ ∉ Set.Ioo (-1 : ℝ) 1 → χ θ = 0 := fun θ hθ => by
    by_contra k
    exact hθ (hsupp (subset_tsupport χ k))
  have hmem : ∀ θ, f θ ≠ 0 → E + δ * θ ∈ Set.Icc j₁ j₂ := by
    intro θ hθ
    have h1 : θ ∈ Set.Ioo (-1 : ℝ) 1 := by
      by_contra k
      exact hθ (by rw [hf]; change (χ θ : ℂ) = 0; rw [hzero θ k, Complex.ofReal_zero])
    have h2 : δ * θ ≤ δ := mul_le_of_le_one_right hδ.le h1.2.le
    have h3 : -δ ≤ δ * θ := by
      have := mul_le_mul_of_nonneg_left h1.1.le hδ.le
      rwa [mul_neg_one] at this
    exact ⟨by linarith only [hj1, h3], by linarith only [hj2, h2]⟩
  obtain ⟨hint, heq⟩ := shell_identity h14 hAlg hH hΦ hY hA hδ hψ (f := f) (g := 1) hfb
    ⟨measurable_const, 1, fun _ => norm_one.le⟩ hmem
  set R : ℝ → ℝ := fun θ => χ θ ^ 2 * (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ
    (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)).re with hR
  have hre : ∀ θ, (((‖f θ‖ ^ 2 : ℝ) : ℂ) * (1 : ℝ → ℂ) (E + δ * θ) * (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ
      (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ))).re = R θ := by
    intro θ
    rw [Pi.one_apply, mul_one, Complex.re_ofReal_mul, hf, hR]
    change ‖(χ θ : ℂ)‖ ^ 2 * _ = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRi : Integrable R := hint.re.congr (Filter.Eventually.of_forall hre)
  refine ⟨hRi.integrableOn, ?_⟩
  have hR0 : ∀ θ, θ ∉ Set.Icc (-1 : ℝ) 1 → R θ = 0 := fun θ hθ => by
    simp only [hR]
    rw [hzero θ fun k => hθ (Set.Ioo_subset_Icc_self k), zero_pow two_ne_zero, zero_mul]
  have h1 : Φ (1 : ℝ → ℂ) = 1 := (hAlg (Hil M) _ Φ hΦ).1
  rw [h1, one_apply_eq_self] at heq
  have e : filterFn χ E δ = fun s => f ((s - E) / δ) := rfl
  have h2 := congrArg Complex.re heq
  rw [inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, ← integral_re hint] at h2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hR0, filterMass, e]
  refine Eq.trans ?_ (h2.trans (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall hre))))
  simp [sq]

/-- **Step 3 of the proof of Proposition 19.3**: the narrow widths. -/
lemma narrow (h14 : QD.M14SplitClaim.Stmt) (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hne : χ ≠ 0) (l : ℕ) :
    ∃ c₁ c : ℝ, 0 < c₁ ∧ 0 < c ∧
      ∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M), IsShellSetting H →
        IsBorelCalculus (hamOp H).closure Φ →
      ∀ (x₀ : Site) (E δ K j₁ j₂ : ℝ), 0 < δ → 1 ≤ K → δ ≤ 1 → -3 ≤ j₁ → j₁ ≤ E - δ → E + δ ≤ j₂ → j₂ ≤ 3 →
        ShellBounds H Φ x₀ l K (Set.Icc j₁ j₂) →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ → δ ≤ c₁ * (K ^ (l + 2 + (l + 1) ^ 2))⁻¹ →
        c * (K ^ 3)⁻¹ * (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤
            filterMass Φ χ E δ ψ ∧
          c * (K ^ (1 + 2 * (l + 1) ^ 2))⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ := by
  obtain ⟨g, hg, hgram⟩ := exists_gram hχ hsupp hne l
  set N : ℝ := ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  set cl := outwardConst l with hcl
  have hcl0 : 0 < cl := outwardConst_pos l
  set c₁ : ℝ := min cl (cl * √(g / (4 * (N + 1)))) with hc₁
  have hsq0 : 0 < √(g / (4 * (N + 1))) := Real.sqrt_pos.2 (div_pos hg (by positivity))
  have hc₁0 : 0 < c₁ := lt_min hcl0 (mul_pos hcl0 hsq0)
  set c : ℝ := min (g * cl ^ 2 / (4 * Real.pi)) (g / (20 * Real.pi)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c₁, c, hc₁0, hc0, ?_⟩
  intro M H Φ hH hΦ x₀ E δ K j₁ j₂ hδ hK hδ1 hj3 hj1 hj2 hj4 ⟨Y, hY⟩ ψ hψ hsmall
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hE : E ∈ Set.Icc j₁ j₂ := ⟨by linarith only [hj1, hδ], by linarith only [hj2, hδ]⟩
  have hE3 : |E| ≤ 3 := abs_le.2 ⟨hj3.trans hE.1, hE.2.trans hj4⟩
  have hA := (hY.1.2.2 E hE).1
  obtain ⟨u, hw, hu, ⟨j, hj, hbig⟩, htop⟩ := coeff_data hH hY hK hE hE3 hδ.le hψ
  obtain ⟨hRi, hmass⟩ := mass_eq h14 hAlg hH hΦ hY hA hδ hj1 hj2 hψ hχ hsupp
  set W : ℕ → (shellBall x₀ (l + 1) × Fin M → ℂ) := fun k => shellCoeff H x₀ l E δ ψ k with hW
  set S : ℝ := ∑ k ∈ Finset.range (l + 1), vecNorm2 (u k) ^ 2 with hS
  set t : ℝ := vecNorm2 (W (l + 1)) with ht
  have ht0 : 0 ≤ t := vecNorm2_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the lower bound of `S`
  have hSlow : δ ^ (2 * l) * cl ^ 2 * (K ^ (2 * (l + 1) ^ 2))⁻¹ ≤ S := by
    have h1 : δ ^ l * (cl * (K ^ ((l + 1) ^ 2))⁻¹) ≤ vecNorm2 (u j) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 hj) (by positivity)).trans hbig
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    refine le_trans (le_of_eq ?_) (h2.trans (Finset.single_le_sum (f := fun k => vecNorm2 (u k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    rw [pow_mul' δ, pow_mul' K, ← inv_pow]
    ring
  -- smallness of the last coefficient
  have hδK : δ ^ 2 * K ^ (2 * (l + 2 + (l + 1) ^ 2)) ≤ c₁ ^ 2 := by
    have h1 : δ * K ^ (l + 2 + (l + 1) ^ 2) ≤ c₁ := by
      rwa [← le_div_iff₀ (pow_pos hK0 _), div_eq_mul_inv]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, ← pow_mul, mul_comm (l + 2 + (l + 1) ^ 2)] at h2
  have htS : K * N * t ^ 2 ≤ g / (4 * K) * S := by
    have h1 : t ^ 2 ≤ δ ^ (2 * l + 2) * K ^ (2 * l + 2) := by
      refine (pow_le_pow_left₀ ht0 htop 2).trans_eq ?_
      ring
    have hc2 : c₁ ^ 2 ≤ cl ^ 2 * (g / (4 * (N + 1))) := by
      have h := pow_le_pow_left₀ hc₁0.le (min_le_right cl (cl * √(g / (4 * (N + 1))))) 2
      rwa [mul_pow, Real.sq_sqrt (div_nonneg hg.le (by positivity))] at h
    have hsplit : K ^ (2 * (l + 2 + (l + 1) ^ 2)) = K ^ (2 * (l + 1) ^ 2) * K ^ (2 * l + 2) * K ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    have h2 : δ ^ 2 * K ^ (2 * l + 2) * K ^ 2 ≤ cl ^ 2 * (g / (4 * (N + 1))) * (K ^ (2 * (l + 1) ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hK0 _)]
      refine le_trans (le_of_eq ?_) (hδK.trans hc2)
      rw [hsplit]
      ring
    have h3 : (N + 1) * (K ^ 2 * t ^ 2) ≤ g / 4 * S := by
      have h4 : K ^ 2 * t ^ 2 ≤ g / (4 * (N + 1)) * (δ ^ (2 * l) * cl ^ 2 * (K ^ (2 * (l + 1) ^ 2))⁻¹) := by
        refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg K)).trans ?_
        have h5 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ.le (2 * l))
        refine le_trans (le_of_eq ?_) (h5.trans_eq (by ring))
        ring
      have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left hSlow
        (div_nonneg hg.le (by positivity)))) (show 0 ≤ N + 1 by positivity)
      refine h6.trans_eq ?_
      field_simp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h7 : 0 ≤ K ^ 2 * t ^ 2 := by positivity
    linarith only [h3, h7]
  -- the integral
  set U : ℝ → (shellSet x₀ l × Fin M → ℂ) := fun θ => ∑ k ∈ Finset.range (l + 1), (θ : ℂ) ^ k • u k with hU
  have hUi : IntegrableOn (fun θ => χ θ ^ 2 * vecNorm2 (U θ) ^ 2) (Set.Icc (-1) 1) := by
    refine Continuous.integrableOn_Icc ((hχ.pow 2).mul ?_)
    simp only [vecNorm2_sq, hU, Finset.sum_apply, Pi.smul_apply]
    refine continuous_finsetSum _ fun b _ => ((continuous_finsetSum _ fun k _ => ?_).norm.pow 2)
    exact (Complex.continuous_ofReal.pow _).smul continuous_const
  have hχi : IntegrableOn (fun θ => χ θ ^ 2) (Set.Icc (-1 : ℝ) 1) := (hχ.pow 2).integrableOn_Icc
  have hpt : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      1 / (2 * K) * (χ θ ^ 2 * vecNorm2 (U θ) ^ 2) - K * t ^ 2 * χ θ ^ 2 ≤
        χ θ ^ 2 * (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)).re := by
    intro θ _
    by_cases hχθ : χ θ = 0
    · simp [hχθ]
    have hθ := hsupp (subset_tsupport χ hχθ)
    have hθ1 : |θ| ≤ 1 := abs_le.2 ⟨hθ.1.le, hθ.2.le⟩
    have hs : E + δ * θ ∈ Set.Icc j₁ j₂ := by
      have h2 : δ * θ ≤ δ := mul_le_of_le_one_right hδ.le hθ.2.le
      have h3 : -δ ≤ δ * θ := by
        have := mul_le_mul_of_nonneg_left hθ.1.le hδ.le
        rwa [mul_neg_one] at this
      exact ⟨by linarith only [hj1, h3], by linarith only [hj2, h2]⟩
    set Z := Y (E + δ * θ) with hZ
    set q : shellBall x₀ (l + 1) × Fin M → ℂ := -(shellLoad H x₀ l *ᵥ U θ) with hq
    set r : shellBall x₀ (l + 1) × Fin M → ℂ := (θ : ℂ) ^ (l + 1) • W (l + 1) with hr
    have hp : shellPoly H x₀ l E δ ψ θ = q + r := by
      rw [shellPoly, Finset.sum_range_succ, hq, hr, hU]
      congr 1
      change _ = -(shellLoad H x₀ l *ᵥ ∑ k ∈ Finset.range (l + 1), (θ : ℂ) ^ k • u k)
      rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Matrix.mulVec_smul, hw k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), smul_neg]
    have h1 := form_split (hY.2.1.2.1 _ hs).1 q r
    rw [← hp, ← hZ] at h1
    have h2 : K⁻¹ * vecNorm2 (U θ) ^ 2 ≤ (star q ⬝ᵥ (Z *ᵥ q)).re := by
      have h := lower_shellLoad hY hs (U θ)
      rwa [hq, star_neg, Matrix.mulVec_neg, neg_dotProduct_neg]
    have h3 : (star r ⬝ᵥ (Z *ᵥ r)).re ≤ K * t ^ 2 := by
      refine (form_le_matOpNorm Z r).trans (mul_le_mul (hY.2.1.2.1 _ hs).2 ?_ (sq_nonneg _) hK0.le)
      refine pow_le_pow_left₀ (vecNorm2_nonneg _) ?_ 2
      rw [hr, vecNorm2_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left ht0 (pow_le_one₀ (abs_nonneg _) hθ1)
    have h4 : 1 / (2 * K) * vecNorm2 (U θ) ^ 2 - K * t ^ 2 ≤
        (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Z *ᵥ shellPoly H x₀ l E δ ψ θ)).re := by
      have e : 1 / (2 * K) * vecNorm2 (U θ) ^ 2 = K⁻¹ * vecNorm2 (U θ) ^ 2 / 2 := by ring
      rw [e]
      linarith only [h1, h2, h3]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ θ)))
    ring
  have hint : g / (4 * K) * S ≤ ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 *
      (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)).re := by
    have h1 := setIntegral_mono_on ((hUi.const_mul (1 / (2 * K))).sub (hχi.const_mul (K * t ^ 2))) hRi
      measurableSet_Icc hpt
    rw [integral_sub' (hUi.const_mul (1 / (2 * K))) (hχi.const_mul (K * t ^ 2)), integral_const_mul,
      integral_const_mul, ← hN] at h1
    have h2 : g * S ≤ ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 * vecNorm2 (U θ) ^ 2 := hgram _ u
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * K) by positivity)
    have e1 : K * t ^ 2 * N = K * N * t ^ 2 := by ring
    have e2 : 1 / (2 * K) * (g * S) = 2 * (g / (4 * K) * S) := by ring
    linarith only [h1, h3, htS, e1, e2]
  have hZ : g * δ / (4 * Real.pi * K) * S ≤ filterMass Φ χ E δ ψ := by
    rw [hmass]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hint (div_nonneg hδ.le Real.pi_pos.le))
    ring
  refine ⟨?_, ?_⟩
  · -- all the coefficients are controlled by `S`
    have hWk : ∀ k ∈ Finset.range (l + 1), vecNorm2 (W k) ^ 2 ≤ (1 + K) ^ 2 * vecNorm2 (u k) ^ 2 := by
      intro k hk
      rw [← mul_pow]
      refine pow_le_pow_left₀ (vecNorm2_nonneg _) ?_ 2
      have e : W k = (-1 : ℂ) • (shellLoad H x₀ l *ᵥ u k) := by
        rw [neg_one_smul]
        exact hw k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [e, vecNorm2_smul, norm_neg, norm_one, one_mul]
      exact vecNorm2_shellLoad_le hK0.le hY.1.1 _
    have htS' : t ^ 2 ≤ S := by
      have h1 : t ≤ δ ^ l * (cl * (K ^ ((l + 1) ^ 2))⁻¹) := by
        refine htop.trans ?_
        have h2 : δ * K ^ (l + 1 + (l + 1) ^ 2) ≤ cl := by
          have h3 : δ * K ^ (l + 2 + (l + 1) ^ 2) ≤ c₁ := by
            rwa [← le_div_iff₀ (pow_pos hK0 _), div_eq_mul_inv]
          refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) hδ.le)
            (h3.trans (min_le_left _ _))
        rw [pow_add K, ← mul_assoc, ← le_div_iff₀ (pow_pos hK0 _), div_eq_mul_inv] at h2
        rw [pow_succ δ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ.le _)
      refine (pow_le_pow_left₀ ht0 h1 2).trans (le_trans (le_of_eq ?_) hSlow)
      rw [pow_mul' δ, pow_mul' K, ← inv_pow]
      ring
    have hsum : ∑ k ∈ Finset.range (l + 2), vecNorm2 (W k) ^ 2 ≤ 5 * K ^ 2 * S := by
      rw [Finset.sum_range_succ, ← ht]
      have h1 := Finset.sum_le_sum hWk
      rw [← Finset.mul_sum, ← hS] at h1
      have h2 : (1 + K) ^ 2 + 1 ≤ 5 * K ^ 2 := by nlinarith only [hK]
      have h3 := mul_le_mul_of_nonneg_right h2 hS0
      linarith only [h1, htS', h3]
    have hfin : g / (20 * Real.pi) * (K ^ 3)⁻¹ * (δ * (5 * K ^ 2 * S)) = g * δ / (4 * Real.pi * K) * S := by
      field_simp
      ring
    refine le_trans ?_ (hfin.trans_le hZ)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (mul_le_mul_of_nonneg_left hsum hδ.le)
      (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  · have h1 := mul_le_mul_of_nonneg_left hSlow (show 0 ≤ g * δ / (4 * Real.pi * K) by positivity)
    have e : g * δ / (4 * Real.pi * K) * (δ ^ (2 * l) * cl ^ 2 * (K ^ (2 * (l + 1) ^ 2))⁻¹) =
        g * cl ^ 2 / (4 * Real.pi) * (K ^ (1 + 2 * (l + 1) ^ 2))⁻¹ * δ ^ (2 * l + 1) := by
      rw [pow_add K, pow_one, pow_succ δ]
      field_simp
    rw [e] at h1
    refine le_trans ?_ (h1.trans hZ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (pow_nonneg hδ.le _)

/-- `‖F(H)ψ‖² = ∫ |F|² dμ_ψ`, and hence the order of the filters. -/
lemma norm_calc_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    (hΦ : IsBorelCalculus A Φ) {F G : ℝ → ℂ} (hF : BddBorel F) (hG : BddBorel G) {c : ℝ}
    (h : ∀ s, c ^ 2 * ‖G s‖ ^ 2 ≤ ‖F s‖ ^ 2) (ψ : Hil M) : c ^ 2 * ‖Φ G ψ‖ ^ 2 ≤ ‖Φ F ψ‖ ^ 2 := by
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  have := hμ.1
  have key : ∀ T : ℝ → ℂ, BddBorel T →
      ‖Φ T ψ‖ ^ 2 = ∫ s, ‖T s‖ ^ 2 ∂μ ∧ Integrable (fun s => ‖T s‖ ^ 2) μ := by
    intro T hT
    have hprod := hT.conj.mul hT
    have e : (fun s => starRingEnd ℂ (T s) * T s) = fun s => ((‖T s‖ ^ 2 : ℝ) : ℂ) := by
      funext s
      rw [Complex.conj_mul']
      push_cast
      rfl
    have h1 : ⟪Φ T ψ, Φ T ψ⟫_ℂ = ⟪ψ, Φ (fun s => starRingEnd ℂ (T s) * T s) ψ⟫_ℂ := by
      rw [calc_adjoint hAlg hΦ hT, ← calc_mul hAlg hΦ hT.conj hT]
    rw [hint _ hprod.1 hprod.2, e, integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h1
    refine ⟨Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h1), ?_⟩
    obtain ⟨C, hC⟩ := hT.2
    refine Integrable.of_bound (hT.1.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC s) 2
  rw [(key F hF).1, (key G hG).1, ← integral_const_mul]
  exact integral_mono ((key G hG).2.const_mul _) (key F hF).2 h

lemma bddBorel_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (E δ : ℝ) :
    BddBorel (filterFn χ E δ) := by
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (((subset_tsupport χ).trans hsupp).trans Set.Ioo_subset_Icc_self)
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hcs
  exact ⟨Complex.measurable_ofReal.comp (hχ.measurable.comp ((measurable_id.sub_const E).div_const δ)), C,
    fun s => (Complex.norm_real _).trans_le (hC _)⟩

/-- **Proposition 19.3 (b)**. -/
lemma retained (h14 : QD.M14SplitClaim.Stmt) (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (l : ℕ) {χ : ℝ → ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hne : χ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M), IsShellSetting H →
      IsBorelCalculus (hamOp H).closure Φ →
    ∀ (x₀ : Site) (E δ K j₁ j₂ : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ K → -3 ≤ j₁ → j₁ ≤ E - δ → E + δ ≤ j₂ → j₂ ≤ 3 →
      ShellBounds H Φ x₀ l K (Set.Icc j₁ j₂) →
    ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      c * K ^ (-(3 * ((l : ℝ) + 2) ^ 3)) *
          max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤
        filterMass Φ χ E δ ψ := by
  set g₀ : ℝ → ℝ := fun t => max 0 (1 / 2 - |t|) with hg₀
  have hg₀c : Continuous g₀ := continuous_const.max (continuous_const.sub continuous_abs)
  have hg₀s : Function.support g₀ ⊆ Set.Ioo (-(1 / 2)) (1 / 2) := by
    intro t ht
    refine abs_lt.1 ?_
    by_contra k
    exact ht (max_eq_left (by linarith only [not_lt.1 k]))
  have hg₀t : tsupport g₀ ⊆ Set.Ioo (-1) 1 :=
    (closure_minimal (hg₀s.trans Set.Ioo_subset_Icc_self) isClosed_Icc).trans
      (Set.Icc_subset_Ioo (by norm_num) (by norm_num))
  have hg₀n : g₀ ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hg₀] at this
  obtain ⟨c₁, c, hc₁, hc, hnar⟩ := narrow h14 hAlg hχ hsupp hne l
  obtain ⟨d₁, d, hd₁, hd, hnar₀⟩ := narrow h14 hAlg hg₀c hg₀t hg₀n l
  -- a window on which `|χ|` is bounded below
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hne
  have ht₀1 := hsupp (subset_tsupport χ ht₀)
  have habs : |t₀| < 1 := abs_lt.2 ht₀1
  obtain ⟨c', hc', hc'1, hwin⟩ : ∃ c' : ℝ, 0 < c' ∧ |t₀| + c' < 1 ∧ ∀ t, |t - t₀| ≤ c' → c' ≤ |χ t| := by
    have hpos : 0 < |χ t₀| / 2 := half_pos (abs_pos.2 ht₀)
    obtain ⟨r, hr, h⟩ := Metric.continuous_iff.1 hχ.abs t₀ _ hpos
    refine ⟨min (min (r / 2) (|χ t₀| / 2)) ((1 - |t₀|) / 2),
      lt_min (lt_min (half_pos hr) hpos) (half_pos (sub_pos.2 habs)), ?_, fun t ht => ?_⟩
    · have := min_le_right (min (r / 2) (|χ t₀| / 2)) ((1 - |t₀|) / 2)
      linarith only [this, habs]
    · have h1 : dist t t₀ < r := by
        rw [Real.dist_eq]
        exact (ht.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr)
      have h2 := h t h1
      rw [Real.dist_eq, abs_lt] at h2
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith only [h2.1])
  set m : ℝ := min (min c₁ d₁) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min hc₁ hd₁) one_pos
  set c₄ : ℝ := c' ^ 2 * d * (c' * m) ^ (2 * l + 1) / (4 * (l + 2)) with hc₄
  have hc₄0 : 0 < c₄ := by positivity
  refine ⟨min c c₄, lt_min hc hc₄0, ?_⟩
  intro M H Φ hH hΦ x₀ E δ K j₁ j₂ hδ hδ1 hK hj3 hj1 hj2 hj4 hSB ψ hψ
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set n : ℕ := 3 * (l + 2) ^ 3 with hn
  have hrpow : K ^ (-(3 * ((l : ℝ) + 2) ^ 3)) = (K ^ n)⁻¹ := by
    rw [Real.rpow_neg hK0.le, ← Real.rpow_natCast K n, hn]
    push_cast
    rfl
  set W : ℝ := ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmax0 : 0 ≤ max (δ ^ (2 * l + 1)) (δ * W) := (pow_nonneg hδ.le _).trans (le_max_left _ _)
  have hinv : ∀ i : ℕ, i ≤ n → (K ^ n)⁻¹ ≤ (K ^ i)⁻¹ := fun i hi =>
    inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK hi)
  have hn1 : (2 * l ^ 3 + 9 * l ^ 2 + 15 * l + 10 : ℕ) ≤ n := by
    rw [hn]
    ring_nf
    omega
  rw [hrpow]
  by_cases hsmall : δ ≤ c₁ * (K ^ (l + 2 + (l + 1) ^ 2))⁻¹
  · obtain ⟨h1, h2⟩ := hnar M H Φ hH hΦ x₀ E δ K j₁ j₂ hδ hK hδ1 hj3 hj1 hj2 hj4 hSB ψ hψ hsmall
    have h3 : 3 ≤ n := by
      have : 10 ≤ 2 * l ^ 3 + 9 * l ^ 2 + 15 * l + 10 := Nat.le_add_left _ _
      omega
    have h4 : 1 + 2 * (l + 1) ^ 2 ≤ n := by
      refine le_trans ?_ hn1
      ring_nf
      omega
    have hb : ∀ i ≤ n, min c c₄ * (K ^ n)⁻¹ ≤ c * (K ^ i)⁻¹ := fun i hi =>
      mul_le_mul (min_le_left _ _) (hinv i hi) (by positivity) hc.le
    rw [mul_max_of_nonneg _ _ (mul_nonneg (le_min hc.le hc₄0.le) (by positivity))]
    exact max_le ((mul_le_mul_of_nonneg_right (hb _ h4) (pow_nonneg hδ.le _)).trans h2)
      ((mul_le_mul_of_nonneg_right (hb _ h3) (mul_nonneg hδ.le hW0)).trans h1)
  · -- Step 4: a narrower window
    obtain ⟨Y, hY⟩ := hSB
    set e : ℕ := l + 2 + (l + 1) ^ 2 with he
    set δ' : ℝ := c' * m * (K ^ e)⁻¹ with hδ'
    have hKe : (K ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
    have hδ'0 : 0 < δ' := by positivity
    have hmc : m ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hmd : m ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hc'le : c' ≤ 1 := by
      have := abs_nonneg t₀
      linarith only [hc'1, this]
    have hδ'δ : δ' ≤ c' * δ := by
      rw [hδ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmc (by positivity)).trans
        (not_le.1 hsmall).le) hc'.le
    have hδ'1 : δ' ≤ 1 := hδ'δ.trans ((mul_le_mul hc'le hδ1 hδ.le zero_le_one).trans_eq (one_mul 1))
    have hδ'd : δ' ≤ d₁ * (K ^ e)⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (mul_le_of_le_one_left hm0.le hc'le).trans hmd
    set E' : ℝ := E + δ * t₀ with hE'
    have hroom : δ * |t₀| + δ' ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_left hc'1.le hδ.le
      rw [mul_add, mul_one] at h1
      have h2 : δ' ≤ δ * c' := by rwa [mul_comm δ]
      linarith only [h1, h2]
    have ht1 : δ * t₀ ≤ δ * |t₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
    have ht2 : -(δ * |t₀|) ≤ δ * t₀ := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hδ.le
    have hj1' : j₁ ≤ E' - δ' := by linarith only [hj1, hroom, ht2, hE']
    have hj2' : E' + δ' ≤ j₂ := by linarith only [hj2, hroom, ht1, hE']
    have h2 := (hnar₀ M H Φ hH hΦ x₀ E' δ' K j₁ j₂ hδ'0 hK hδ'1 hj3 hj1' hj2' hj4 ⟨Y, hY⟩ ψ hψ hδ'd).2
    -- the narrow filter is dominated by the given one
    have hcmp : c' ^ 2 * filterMass Φ g₀ E' δ' ψ ≤ filterMass Φ χ E δ ψ := by
      refine norm_calc_le hAlg hΦ (bddBorel_filterFn hχ hsupp E δ) (bddBorel_filterFn hg₀c hg₀t E' δ')
        (fun s => ?_) ψ
      rw [filterFn, filterFn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hc'.le (abs_nonneg _)) ?_ 2
      by_cases hz : g₀ ((s - E') / δ') = 0
      · rw [hz, abs_zero, mul_zero]
        exact abs_nonneg _
      have h3 : |(s - E') / δ'| < 1 / 2 := abs_lt.2 (hg₀s hz)
      have h4 : |g₀ ((s - E') / δ')| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith only [abs_nonneg ((s - E') / δ')])
      have h5 : |s - E'| ≤ δ' := by
        rw [abs_div, abs_of_pos hδ'0, div_lt_iff₀ hδ'0] at h3
        linarith only [h3, hδ'0]
      have h6 : |(s - E) / δ - t₀| ≤ c' := by
        have e : (s - E) / δ - t₀ = (s - E') / δ := by
          rw [hE']
          field_simp
          ring
        rw [e, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        exact h5.trans hδ'δ
      exact (mul_le_of_le_one_right hc'.le h4).trans (hwin _ h6)
    -- the sizes of all the coefficients
    have hE : E ∈ Set.Icc j₁ j₂ := ⟨by linarith only [hj1, hδ], by linarith only [hj2, hδ]⟩
    have hE3 : |E| ≤ 3 := abs_le.2 ⟨hj3.trans hE.1, hE.2.trans hj4⟩
    obtain ⟨u, hw, hu, -, htop⟩ := coeff_data hH hY hK hE hE3 hδ.le hψ
    have hWk : ∀ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2 ≤ 4 * K ^ (2 * l + 4) := by
      intro k hk
      have h1 : vecNorm2 (shellCoeff H x₀ l E δ ψ k) ≤ 2 * K ^ (l + 2) := by
        rcases Nat.lt_or_ge k (l + 1) with hkl | hkl
        · have hk' : k ≤ l := Nat.lt_succ_iff.1 hkl
          have e : shellCoeff H x₀ l E δ ψ k = (-1 : ℂ) • (shellLoad H x₀ l *ᵥ u k) := by
            rw [neg_one_smul]
            exact hw k hk'
          rw [e, vecNorm2_smul, norm_neg, norm_one, one_mul]
          refine (vecNorm2_shellLoad_le hK0.le hY.1.1 _).trans ?_
          have h3 : vecNorm2 (u k) ≤ K ^ (l + 1) :=
            (hu k hk').trans ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1)).trans
              (pow_le_pow_right₀ hK (by omega)))
          refine (mul_le_mul (show 1 + K ≤ 2 * K by linarith only [hK]) h3 (vecNorm2_nonneg _)
            (by positivity)).trans_eq ?_
          ring
        · have e : k = l + 1 := by
            have := Finset.mem_range.1 hk
            omega
          rw [e]
          refine htop.trans ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1)).trans ?_)
          have h3 : K ^ (l + 1) ≤ K ^ (l + 2) := pow_le_pow_right₀ hK (by omega)
          have h4 : 0 ≤ K ^ (l + 2) := by positivity
          linarith only [h3, h4]
      refine (pow_le_pow_left₀ (vecNorm2_nonneg _) h1 2).trans_eq ?_
      ring
    have hWle : W ≤ 4 * (l + 2) * K ^ (2 * l + 4) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hWk).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hmaxle : max (δ ^ (2 * l + 1)) (δ * W) ≤ 4 * (l + 2) * K ^ (2 * l + 4) := by
      refine max_le ((pow_le_one₀ hδ.le hδ1).trans ?_) ((mul_le_of_le_one_left hW0 hδ1).trans hWle)
      have h1 : (1 : ℝ) ≤ K ^ (2 * l + 4) := one_le_pow₀ hK
      have h2 : (1 : ℝ) ≤ 4 * (l + 2) := by
        have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith only [this]
      exact one_le_mul_of_one_le_of_one_le h2 h1
    set i : ℕ := 1 + 2 * (l + 1) ^ 2 + e * (2 * l + 1) with hi
    have hin : i + (2 * l + 4) ≤ n := by
      refine le_trans (le_of_eq ?_) hn1
      rw [hi, he]
      ring
    have hlow : c' ^ 2 * d * (c' * m) ^ (2 * l + 1) * (K ^ i)⁻¹ ≤ filterMass Φ χ E δ ψ := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h2 (sq_nonneg c')).trans hcmp)
      rw [hδ', mul_pow (c' * m), inv_pow, ← pow_mul, hi, pow_add K (1 + 2 * (l + 1) ^ 2), mul_inv]
      ring
    refine le_trans ?_ hlow
    have h3 : (K ^ n)⁻¹ * K ^ (2 * l + 4) ≤ (K ^ i)⁻¹ := by
      rw [inv_mul_le_iff₀ (pow_pos hK0 _), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hK0 _), ← pow_add, add_comm]
      exact pow_le_pow_right₀ hK hin
    calc min c c₄ * (K ^ n)⁻¹ * max (δ ^ (2 * l + 1)) (δ * W)
        ≤ c₄ * (K ^ n)⁻¹ * (4 * (l + 2) * K ^ (2 * l + 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hmaxle hmax0 (by positivity)
      _ = c' ^ 2 * d * (c' * m) ^ (2 * l + 1) * ((K ^ n)⁻¹ * K ^ (2 * l + 4)) := by
        rw [hc₄]
        have : (0 : ℝ) < l + 2 := by positivity
        field_simp
      _ ≤ c' ^ 2 * d * (c' * m) ^ (2 * l + 1) * (K ^ i)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Proposition 19.3**. -/
theorem proof : QD.M14SplitClaim.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt → QD.Shells.Stmt := by
  intro h14 hAlg
  refine ⟨?_, fun l χ hχ hsupp hne => retained h14 hAlg l hχ hsupp hne⟩
  intro M H Φ hH hΦ x₀ l E δ K j₁ j₂ hδ _ _ _ hj1 hj2 _ Y hY ψ hψ S
  have hE : E ∈ Set.Icc j₁ j₂ := ⟨by linarith only [hj1, hδ], by linarith only [hj2, hδ]⟩
  have hA := (hY.1.2.2 E hE).1
  exact ⟨shell_expansion h14 hH hA hδ hψ, fun f g hf hg hfb hgb hsupp =>
    shell_identity h14 hAlg hH hΦ hY hA hδ hψ ⟨hf, hfb⟩ ⟨hg, hgb⟩ hsupp⟩

end QD.Shells
