module

public import QD.Proofs.Critical.Key
public import QD.Proofs.Critical.Prefix

/-!
# Proposition 22.2: the conclusions at one realization, one centre, one preparation and one width

proof of Proposition 22.2: on the events of Corollary 19.5, Proposition 21.4 and Lemma 22.6, at the level `J` of `r`: the mass
bound
`Z_H ≥ r^{-1}δ^{2l+1}`, the invertibility of `A(E)`, the limit `Y₀ = Y(E)`, and for every pair `(a_M, ρ_M)` of Proposition 17.2
and every
`|t| ≤ T` the conclusions of `key`; the law `Γ` and its moments come from Lemma 22.4.
-/

@[expose] public section

open MeasureTheory Real UnboundedSpectral
open scoped ContDiff Matrix ComplexOrder

namespace QD.Critical

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

/-- **The conclusions at one point.** -/
theorem point (hAlg : BorelCalculusAlgebra.Stmt) (hShells : QD.Shells.Stmt) (hSpread : QD.M16Spread.Stmt)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hχ0 : χ ≠ 0)
    (hΦ : IsBorelCalculus (hamOp H).closure Φ) (hH : IsShellSetting H)
    {μc : Measure Cond} {B a b δmax σ β T Csupp r J K : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1 / 8000) (hB1 : 1 < B) (hβ : 0 < β) (hβ1 : β < 1 / 10) (hβσ : 8000 * B * β ≤ σ)
    (hCsupp : 0 < Csupp) (hT : 0 ≤ T)
    (hδ0 : 0 < δmax) (hδ1 : δmax ≤ 1) (ha3 : -3 ≤ a - δmax) (hb3 : b + δmax ≤ 3)
    (hE : E ∈ Set.Icc a b) (hEI : E ∈ Set.Ioo (-2 : ℝ) 2) (hx₀ : Site.norm x₀ ≤ Csupp * r)
    {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ)
    (hr1 : 1 ≤ r) (hrδ : δmax⁻¹ ≤ r) (hδr1 : r ^ (-2 : ℝ) ≤ δ) (hδr2 : δ ≤ r ^ (-2 + β))
    (hJ1 : 1 ≤ J) (hrJ1 : J ^ (200 : ℝ) ≤ r) (hrJ2 : r < J ^ (200 * B))
    (hK1 : 1 ≤ K) (hKr : K ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ r ^ (β / 10 ^ 7))
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hSB : ShellBoundsWith H Φ x₀ l K (Set.Icc (a - δmax) (b + δmax)) Y)
    (hYim : ∀ s ∈ Set.Icc (a - δmax) (b + δmax), IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s))
    (hmass : 0 < δ → δ ≤ δmax → max (δ ^ (2 * l + 1))
      (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤ r ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)
    (hTZ : δ ≤ δmax → r ^ (-(β / 10 ^ 5)) * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ)
    (hTt : δ ≤ δmax → ∀ t : ℝ, |t| ≤ T →
      IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ (4 : ℝ)) {x | 2 * r ^ (σ / (6400 * B)) < ‖x‖} (positionLaw Φ χ E δ r t ψ) ∧
      ∫ x in {x : R3 | 2 * r ^ (σ / (6400 * B)) < ‖x‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂positionLaw Φ χ E δ r t ψ ≤ r ^ (-(1 : ℝ)))
    {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x, |ζ x| ≤ 1) {Cg C₀ : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ R : ℝ, 1 ≤ R → ∀ u x : R3, ∀ i ≤ 12, ‖iteratedFDeriv ℝ i (testFn ζ R u) x‖ ≤ Cg * R ^ 12)
    (hR2 : 2 ≤ (J ^ (σ / 16)) ^ 8) {U : Finset R3}
    (hpartU : ∀ μ μ' : Measure R3, IsProbabilityMeasure μ → IsProbabilityMeasure μ' → ∀ m : ℝ,
      (∀ u ∈ U, |∫ x, ζ ((J ^ (σ / 16)) ^ 8 • (x - u)) ^ 2 ∂μ - ∫ x, ζ ((J ^ (σ / 16)) ^ 8 • (x - u)) ^ 2 ∂μ'| ≤ m) →
        dBL μ μ' ≤ C₀ * ((J ^ (σ / 16)) ^ 8)⁻¹ + 2 * (μ' {x | 2 * (J ^ (σ / 16)) ^ 8 < ‖x‖}).toReal +
          C₀ * ((J ^ (σ / 16)) ^ 8) ^ 6 * m)
    (hDM : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM →
      (diffusionMatrixOf (vStarReal E) ρM aM).IsSymm ∧ IsLoewnerBetween 0 3 (diffusionMatrixOf (vStarReal E) ρM aM))
    (hN1 : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM → ∀ t : ℝ, |t| ≤ T →
      NarrowBlocks Φ x₀ l E δ χ (diffusionMatrixOf (vStarReal E) ρM aM) (fun _ => 1) r t (J ^ (-(150 * σ))))
    (hNU : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM → ∀ t : ℝ, |t| ≤ T → ∀ u ∈ U,
      NarrowBlocks Φ x₀ l E δ χ (diffusionMatrixOf (vStarReal E) ρM aM) (testFn ζ ((J ^ (σ / 16)) ^ 8) u) r t
        (J ^ (-(150 * σ))))
    (hL5 : 2 ≤ J ^ (σ / 32)) (hbig : 2 * epsConst χ l Cg M ≤ J ^ (149 * σ))
    (hC : 2 * epsConst χ l Cg M + 5 * max C₀ 0 +
        5 * momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 2 3 (by norm_num))) Csupp T 2 +
        10 * max C₀ 0 * epsConst χ l Cg M + 1 +
        momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 8 3 (by norm_num))) Csupp T 8 ≤ (J ^ (σ / 16)) ^ 2) :
    r⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧ IsUnit (ballMatrix H x₀ l (E : ℂ)) ∧
    ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM →
      0 < spreadMass H x₀ l E δ ψ χ (Y E) ∧ IsProbabilityMeasure (spreadLaw H x₀ l E δ ψ χ (Y E)) ∧
      (∀ (q : ℝ) (hq : 0 ≤ q), Integrable (fun s : ℝ => |s| ^ q) (spreadLaw H x₀ l E δ ψ χ (Y E)) ∧
        ∫ s, |s| ^ q ∂spreadLaw H x₀ l E δ ψ χ (Y E) ≤ Classical.choose (hSpread χ hχ hsupp hχ0 l q 3 hq)) ∧
      ∀ t : ℝ, |t| ≤ T →
        IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t) ∧
        Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ) ∧
        Integrable (fun x : R3 => ‖x‖ ^ 4)
          (spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t) ∧
        |filterMass Φ χ E δ ψ / spreadMass H x₀ l E δ ψ χ (Y E) - 1| +
            dBL (positionLaw Φ χ E δ r t ψ)
              (spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t) +
            |∫ x, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ -
              ∫ x, ‖x‖ ^ 4 ∂spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t| ≤
          r ^ (-(σ / (1600 * B))) := by
  classical
  have hc : HasCompactSupport χ := hasCompactSupport_of_tsupport hsupp
  have hr : 0 < r := by linarith
  have hJ0 : 0 < J := by linarith
  have hB0 : 0 < B := by linarith
  have hE' : E ∈ Set.Icc (a - δmax) (b + δmax) := ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hδpos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hδr1
  have hδmax' : δ ≤ δmax := hδr2.trans (rpow_width_le hr1 (by linarith) hδ0 hrδ)
  have hsq1 : 1 ≤ r ^ 2 * δ := one_le_sq_mul hr hδr1
  have h₁ : a - δmax ≤ E - δ := by linarith [hE.1]
  have h₂ : E + δ ≤ b + δmax := by linarith [hE.2]
  have hZr : r⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ :=
    (mul_le_mul_of_nonneg_right (inv_le_rpow_neg hr1 hβ1) (pow_nonneg hδpos.le _)).trans (hTZ hδmax')
  have hZ : 0 < filterMass Φ χ E δ ψ := lt_of_lt_of_le (mul_pos (inv_pos.2 hr) (pow_pos hδpos _)) hZr
  obtain ⟨hdec, hYpsd, hKe, hW, hunit⟩ := shell_facts hShells hΦ hH ha3 hb3 hK1 hSB hδpos (hδmax'.trans hδ1) h₁ h₂ hψ
    (hmass hδpos hδmax')
  have hKr' : K ≤ r ^ (β / 10 ^ 7) := by
    have hl3 : (1 : ℝ) ≤ 3 * ((l : ℝ) + 2) ^ 3 := by
      have : (1 : ℝ) ≤ ((l : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      linarith
    calc K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
      _ ≤ K ^ (3 * ((l : ℝ) + 2) ^ 3) := Real.rpow_le_rpow_of_exponent_le hK1 hl3
      _ ≤ _ := hKr
  have hS := fun (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ) (hlim : IsCoeffLimit μc M B E aM ρM) (q : ℝ) (hq : 0 ≤ q) =>
    Classical.choose_spec (hSpread χ hχ hsupp hχ0 l q 3 hq) M H Φ hH hΦ x₀ E δ ψ hEI hδpos hψ (Y E) (hYim E hE')
      (fun _ => hunit) _ (hDM aM ρM hlim).1 (hDM aM ρM hlim).2
  -- the tails of `π_t`
  have hS2 : 2 * r ^ (σ / (6400 * B)) ≤ J ^ (σ / 16) := by
    have h := rpow_le_of_lt_level hr.le hJ1 hrJ2 (div_nonneg hσ.le (by linarith) : 0 ≤ σ / (6400 * B))
    have he : 200 * B * (σ / (6400 * B)) = σ / 32 := by
      field_simp
      ring
    rw [he] at h
    calc 2 * r ^ (σ / (6400 * B)) ≤ 2 * J ^ (σ / 32) := by linarith
      _ ≤ J ^ (σ / 32) * J ^ (σ / 32) := mul_le_mul_of_nonneg_right hL5 (by positivity)
      _ = J ^ (σ / 16) := by
        rw [← Real.rpow_add hJ0]
        congr 1
        ring
  have htail : ∀ t : ℝ, |t| ≤ T →
      ∫ x in {y : R3 | J ^ (σ / 16) < ‖y‖}, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ ≤ ((J ^ (σ / 16)) ^ 4)⁻¹ := by
    intro t ht
    refine (QD.Lib.TailMoments.setIntegral_pow_four_le_of_tail hS2 (hTt hδmax' t ht).1).trans
      (((hTt hδmax' t ht).2).trans ?_)
    have h1 := rpow_neg_le_of_level hJ1 hrJ1 zero_le_one
    have h2 : J ^ (-(200 * 1 : ℝ)) ≤ J ^ (-(σ / 16 * ((4 : ℕ) : ℝ))) :=
      rpow_le_rpow_of_one_le hJ1 (by push_cast; linarith)
    have h3 : ((J ^ (σ / 16)) ^ 4)⁻¹ = J ^ (-(σ / 16 * ((4 : ℕ) : ℝ))) := by
      rw [rpow_pow_nat hJ0.le, ← Real.rpow_neg hJ0.le]
    rw [h3]
    exact h1.trans h2
  -- `key` at every pair and time
  have hk : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ) (hlim : IsCoeffLimit μc M B E aM ρM) (t : ℝ), |t| ≤ T →
      0 < spreadMass H x₀ l E δ ψ χ (Y E) ∧
      IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t) ∧
      |filterMass Φ χ E δ ψ / spreadMass H x₀ l E δ ψ χ (Y E) - 1| +
          dBL (positionLaw Φ χ E δ r t ψ)
            (spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t) +
          |∫ x, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ -
            ∫ x, ‖x‖ ^ 4 ∂spreadComparison H x₀ l E δ ψ χ (Y E) (diffusionMatrixOf (vStarReal E) ρM aM) r t| ≤
        r ^ (-(σ / (1600 * B))) := by
    intro aM ρM hlim t ht
    have hπt := isProbabilityMeasure_positionLaw (r := r) (t := t) hAlg hΦ hZ
    refine key (C₀ := max C₀ 0)
      (C₂ := momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 2 3 (by norm_num))) Csupp T 2)
      (C₈ := momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 8 3 (by norm_num))) Csupp T 8)
      hAlg hΦ hH hχ hc hsupp hδpos h₁ h₂ hψ hdec (hYim E hE') hYpsd hK1 hKe hKr' hZ hW _ hζ hζ1 hCg0 hCg hσ hσ1 hB1
      hβ hβσ hJ1 hrJ1 hrJ2 hR2 U (hN1 aM ρM hlim t ht) (hNU aM ρM hlim t ht) ?_ (le_max_right _ _)
      (momConst_nonneg _ hCsupp.le hT 2) ?_ ?_ (QD.Lib.TailMoments.integrable_pow_four_of_tail (hTt hδmax' t ht).1)
      (htail t ht) hbig hC
    · intro hz
      exact ⟨(hS aM ρM hlim 2 (by norm_num) hz).1, ((hS aM ρM hlim 2 (by norm_num) hz).2.2.2 r t hr (by norm_num)).1⟩
    · intro hz m hm htest
      have := ((hS aM ρM hlim 2 (by norm_num) hz).2.2.2 r t hr (by norm_num)).1
      have hpb := hpartU _ _ inferInstance inferInstance m htest
      have hR0 : 0 < (J ^ (σ / 16)) ^ 8 := by linarith
      have h1 : C₀ * ((J ^ (σ / 16)) ^ 8)⁻¹ ≤ max C₀ 0 * ((J ^ (σ / 16)) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 hR0.le)
      have h2 : C₀ * ((J ^ (σ / 16)) ^ 8) ^ 6 * m ≤ max C₀ 0 * ((J ^ (σ / 16)) ^ 8) ^ 6 * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hm
      linarith
    · intro hz
      have s2 := (hS aM ρM hlim 2 (by norm_num) hz).2.2.2 r t hr (by norm_num)
      have s8 := (hS aM ρM hlim 8 (by norm_num) hz).2.2.2 r t hr (by norm_num)
      have s4 := (hS aM ρM hlim 4 (by norm_num) hz).2.2.2 r t hr (by norm_num)
      exact ⟨s2.2.1, moment_bound x₀ (by norm_num) hr hx₀ ht hsq1 s2.2.2.1, s8.2.1,
        moment_bound x₀ (by norm_num) hr hx₀ ht hsq1 s8.2.2.1, by simpa only [rpow_four] using s4.2.1⟩
  refine ⟨hZr, hunit, fun aM ρM hlim => ?_⟩
  obtain ⟨hz, -, -⟩ := hk aM ρM hlim 0 (by simpa using hT)
  refine ⟨hz, (hS aM ρM hlim 0 le_rfl hz).1, fun q hq => ⟨(hS aM ρM hlim q hq hz).2.1, (hS aM ρM hlim q hq hz).2.2.1⟩,
    fun t ht => ?_⟩
  obtain ⟨-, hρt, hb⟩ := hk aM ρM hlim t ht
  have hπt := isProbabilityMeasure_positionLaw (r := r) (t := t) hAlg hΦ hZ
  exact ⟨hρt, QD.Lib.TailMoments.integrable_pow_four_of_tail (hTt hδmax' t ht).1,
    by simpa only [rpow_four] using ((hS aM ρM hlim 4 (by norm_num) hz).2.2.2 r t hr (by norm_num)).2.1, hb⟩

end QD.Critical
