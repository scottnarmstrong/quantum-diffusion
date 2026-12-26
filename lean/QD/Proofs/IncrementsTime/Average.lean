module

public import QD.Proofs.IncrementsTime.Calculus
public import QD.Proofs.IncrementsTime.Operators
public import QD.Proofs.IncrementsTime.Plancherel
public import QD.Proofs.IncrementsTime.Profiles
public import QD.Lib.AnnealedLaw
public import QD.Lib.GoodAe
public import QD.Lib.PhaseNorm
public import QD.Lib.ESym
public import QD.Lib.PhaseLipschitz
public import QD.Statements.M15.IncrementsColumns
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Statements.BorelCalculusFourier
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 20.4: the column masses and the average over the time window

Source: (20.7): the multiplier bound of Lemma 20.3 in annealed form and
Plancherel in time.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal NNReal Real

namespace QD.IncrementsTime

open QD.Lib.ResolventLimit QD.Lib.ColumnParseval QD.Lib.MatrixCalculus QD.Lib.AnnealedLaw QD.Lib.ESym

variable {M : ℕ}

/-! ### Column masses -/

/-- The normalized weighted column mass `M⁻¹ ∑_x w(x) ‖T_{x x₀}‖²_HS`. -/
noncomputable def mass (wt : Site → ℝ) (x₀ : Site) (T : Hil M →L[ℂ] Hil M) : ℝ≥0∞ :=
  ENNReal.ofReal (M : ℝ)⁻¹ * ∑' x : Site, ENNReal.ofReal (wt x * hsNorm (siteBlock M T x x₀) ^ 2)

/-- The weight `(1 + |x - x₀|)^{2k}`. -/
noncomputable def wk (k : ℕ) (x₀ x : Site) : ℝ :=
  (1 + Site.norm (x - x₀)) ^ (2 * k)

lemma one_le_wk (k : ℕ) (x₀ x : Site) : 1 ≤ wk k x₀ x :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

lemma measurable_mass {X : Type*} [MeasurableSpace X] {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T) (wt : Site → ℝ)
    (x₀ : Site) : Measurable fun s => mass wt x₀ (T s) :=
  (Measurable.tsum fun x => ((measurable_hsNorm_sq hT x x₀).const_mul _).ennreal_ofReal).const_mul _

lemma mass_le_two {wt wt₁ wt₂ : Site → ℝ} {x₀ : Site} {T S₁ S₂ : Hil M →L[ℂ] Hil M} {α : ℝ} (hα : 0 ≤ α)
    (h₁ : ∀ x, 0 ≤ wt₁ x) (h₂ : ∀ x, 0 ≤ wt₂ x)
    (h : ∀ x, wt x * hsNorm (siteBlock M T x x₀) ^ 2 ≤
      α * (wt₁ x * hsNorm (siteBlock M S₁ x x₀) ^ 2 + wt₂ x * hsNorm (siteBlock M S₂ x x₀) ^ 2)) :
    mass wt x₀ T ≤ ENNReal.ofReal α * (mass wt₁ x₀ S₁ + mass wt₂ x₀ S₂) := by
  unfold mass
  rw [← mul_add, ← ENNReal.tsum_add, mul_left_comm, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal α)]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _
  have n₁ := mul_nonneg (h₁ x) (sq_nonneg (hsNorm (siteBlock M S₁ x x₀)))
  have n₂ := mul_nonneg (h₂ x) (sq_nonneg (hsNorm (siteBlock M S₂ x x₀)))
  rw [← ENNReal.ofReal_add n₁ n₂, ← ENNReal.ofReal_mul hα]
  exact ENNReal.ofReal_le_ofReal (h x)

lemma hsNorm_sq_le_two {T S₁ S₂ : Hil M →L[ℂ] Hil M} {x y : Site}
    (h : ∀ o o' : Fin M, ‖ent T (x, o) (y, o')‖ ≤ ‖ent S₁ (x, o) (y, o')‖ + ‖ent S₂ (x, o) (y, o')‖) :
    hsNorm (siteBlock M T x y) ^ 2 ≤
      2 * (hsNorm (siteBlock M S₁ x y) ^ 2 + hsNorm (siteBlock M S₂ x y) ^ 2) := by
  simp only [hsNorm_siteBlock_sq, inner_eq_ent, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (h o o') 2).trans add_sq_le

lemma mass_eq_ofReal (x₀ : Site) (T : Hil M →L[ℂ] Hil M) :
    mass (fun _ => 1) x₀ T = ENNReal.ofReal ((M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M T x x₀) ^ 2) := by
  unfold mass
  simp only [one_mul]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_column T x₀)]

/-- A contraction on the images of the orbitals does not increase the full column mass. -/
lemma mass_one_le {x₀ : Site} {T S : Hil M →L[ℂ] Hil M} (h : ∀ o : Fin M, ‖T (basisVec x₀ o)‖ ≤ ‖S (basisVec x₀ o)‖) :
    mass (fun _ => 1) x₀ T ≤ mass (fun _ => 1) x₀ S := by
  rw [mass_eq_ofReal, mass_eq_ofReal, (hasSum_column T x₀).tsum_eq, (hasSum_column S x₀).tsum_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _)))
  exact Finset.sum_le_sum fun o _ => pow_le_pow_left₀ (norm_nonneg _) (h o) 2

lemma mass_eq_entries (wt : Site → ℝ) (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site) (T : Hil M →L[ℂ] Hil M) :
    mass wt x₀ T = ENNReal.ofReal (M : ℝ)⁻¹ * ∑' x : Site, ENNReal.ofReal (wt x) *
      ∑ o : Fin M, ∑ o' : Fin M, ‖ent T (x, o) (x₀, o')‖ₑ ^ 2 := by
  unfold mass
  congr 1
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_mul (hwt x), hsNorm_siteBlock_sq,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  simp only [inner_eq_ent]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun o' _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma lintegral_mass {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {U : Z → Hil M →L[ℂ] Hil M} (hU : EntryMeasurable U)
    (wt : Site → ℝ) (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site) :
    ∫⁻ s, mass wt x₀ (U s) ∂ρ = ENNReal.ofReal (M : ℝ)⁻¹ * ∑' x : Site, ENNReal.ofReal (wt x) *
      ∑ o : Fin M, ∑ o' : Fin M, ∫⁻ s, ‖ent (U s) (x, o) (x₀, o')‖ₑ ^ 2 ∂ρ := by
  have hm : ∀ a b : Site × Fin M, Measurable fun s => ‖ent (U s) a b‖ₑ ^ 2 := fun a b =>
    (hU a b).enorm.pow_const 2
  have hm2 : ∀ x : Site, Measurable fun s => ∑ o : Fin M, ∑ o' : Fin M, ‖ent (U s) (x, o) (x₀, o')‖ₑ ^ 2 :=
    fun x => Finset.measurable_fun_sum _ fun o _ => Finset.measurable_fun_sum _ fun o' _ => hm _ _
  simp only [mass_eq_entries wt hwt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum fun x => ((hm2 x).const_mul _).aemeasurable]
  congr 1
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun o _ => Finset.measurable_fun_sum _ fun o' _ => hm _ _]
  congr 1
  exact Finset.sum_congr rfl fun o _ => lintegral_finsetSum _ fun o' _ => hm _ _

/-- An inequality between integrals of squared entries passes to the column masses. -/
lemma lintegral_mass_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {S : X → Hil M →L[ℂ] Hil M} {T : Y → Hil M →L[ℂ] Hil M} (hS : EntryMeasurable S) (hT : EntryMeasurable T) {c : ℝ≥0∞}
    {wt : Site → ℝ} (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site)
    (h : ∀ a b : Site × Fin M, ∫⁻ s, ‖ent (S s) a b‖ₑ ^ 2 ∂μ ≤ c * ∫⁻ t, ‖ent (T t) a b‖ₑ ^ 2 ∂ν) :
    ∫⁻ s, mass wt x₀ (S s) ∂μ ≤ c * ∫⁻ t, mass wt x₀ (T t) ∂ν := by
  rw [lintegral_mass μ hS wt hwt x₀, lintegral_mass ν hT wt hwt x₀, mul_left_comm, ← ENNReal.tsum_mul_left (a := c)]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _
  rw [mul_left_comm c]
  refine mul_le_mul_right ?_ _
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => h _ _

/-! ### The symbols -/

lemma bdd_esym (t : ℝ) : Bdd (esym t) :=
  ⟨(continuous_esym t).measurable, 1, fun s => (QD.Lib.PhaseNorm.norm_phase t s).le⟩

lemma continuous_psi_family (hA : BorelCalculusAlgebra.Stmt) {g : ℝ → ℝ → ℂ} (hg : ∀ p, Bdd (g p)) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ p q s, ‖g p s - g q s‖ ≤ L * |p - q|) (h : Mat M) : Continuous fun p => psi h (g p) := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun p q => ?_).continuous
  have hn : Bdd ((-1 : ℂ) • g q) := by
    obtain ⟨hm, C, hC⟩ := hg q
    refine ⟨hm.const_smul _, C, fun s => ?_⟩
    rw [Pi.smul_apply, norm_smul, norm_neg, norm_one, one_mul]
    exact hC s
  have e : psi h (g p) - psi h (g q) = psi h (g p + (-1 : ℂ) • g q) := by
    have e2 : (-1 : ℂ) • psi h (g q) = -psi h (g q) := neg_one_smul ℂ (psi h (g q))
    rw [psi_add hA (hg p) hn, psi_smul hA (hg q), e2, sub_eq_add_neg]
  rw [dist_eq_norm, e, Real.coe_toNNReal _ hL0, Real.dist_eq]
  refine psi_norm hA ((hg p).1.add hn.1) (mul_nonneg hL0 (abs_nonneg _)) (fun s => ?_) h
  rw [Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg]
  exact hL p q s

lemma wmeas_psi {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : EntryMeasurable fun h : Mat M => psi h f :=
  fun a b => measurable_entry_psi a b hf hc

lemma wmeas_family (hA : BorelCalculusAlgebra.Stmt) {g : ℝ → ℝ → ℂ} (hg : ∀ p, Continuous (g p))
    (hc : ∀ p, HasCompactSupport (g p)) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ p q s, ‖g p s - g q s‖ ≤ L * |p - q|) :
    EntryMeasurable fun z : Mat M × ℝ => psi z.1 (g z.2) := by
  intro a b
  have hcont : ∀ h : Mat M, Continuous fun p => ent (psi h (g p)) a b := fun h => by
    have k := continuous_psi_family hA (fun p => bdd_of_compact (hg p) (hc p)) hL0 hL h
    exact continuous_const.inner (k.clm_apply continuous_const)
  have hm : ∀ p : ℝ, StronglyMeasurable fun h : Mat M => ent (psi h (g p)) a b := fun p =>
    (measurable_entry_psi a b (hg p) (hc p)).stronglyMeasurable
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (p : ℝ) (h : Mat M) => ent (psi h (g p)) a b) hcont hm).measurable.comp
      (measurable_swap : Measurable (Prod.swap : Mat M × ℝ → ℝ × Mat M))

lemma exists_lip_esym {F : ℝ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p q s, ‖(esym p * F) s - (esym q * F) s‖ ≤ L * |p - q| := by
  obtain ⟨B, hB⟩ := (hFs.mul_left (f := fun s : ℝ => (s : ℂ))).exists_bound_of_continuous
    (Complex.continuous_ofReal.mul hFc)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun p q s => ?_⟩
  have k := hB s
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs] at k
  rw [Pi.mul_apply, Pi.mul_apply, ← sub_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_right (QD.Lib.PhaseLipschitz.norm_phase_sub_le p q s) (norm_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left k (abs_nonneg _)

lemma wmeas_esym (hA : BorelCalculusAlgebra.Stmt) {F : ℝ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    EntryMeasurable fun z : Mat M × ℝ => psi z.1 (esym z.2 * F) := by
  obtain ⟨L, hL0, hL⟩ := exists_lip_esym hFc hFs
  exact wmeas_family hA (g := fun v => esym v * F) (fun v => (continuous_esym v).mul hFc)
    (fun v => hFs.mul_left) hL0 hL

lemma continuous_tfsym (T' l : ℝ) : Continuous fun s => (tf (T' * (s - l)) : ℂ) :=
  Complex.continuous_ofReal.comp (contDiff_tf.continuous.comp (by fun_prop))

lemma wmeas_tfsym (hA : BorelCalculusAlgebra.Stmt) {T' : ℝ} {F : ℝ → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) :
    EntryMeasurable fun z : Mat M × ℝ => psi z.1 ((fun s => (tf (T' * (s - z.2)) : ℂ)) * F) := by
  obtain ⟨B, hB⟩ := hFs.exists_bound_of_continuous hFc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK⟩ := (contDiff_tf.of_le (m := 1) (by exact_mod_cast le_top)).lipschitzWith_of_hasCompactSupport
    hasCompactSupport_tf one_ne_zero
  refine wmeas_family hA (g := fun l => (fun s => (tf (T' * (s - l)) : ℂ)) * F)
    (fun l => (continuous_tfsym T' l).mul hFc) (fun l => hFs.mul_left) (L := K * |T'| * B)
    (mul_nonneg (mul_nonneg K.2 (abs_nonneg _)) hB0) (fun p q s => ?_)
  rw [Pi.mul_apply, Pi.mul_apply, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
  have k := hK.dist_le_mul (T' * (s - p)) (T' * (s - q))
  rw [dist_eq_norm, Real.dist_eq] at k
  have e : |T' * (s - p) - T' * (s - q)| = |T'| * |p - q| := by
    rw [← mul_sub, abs_mul, abs_sub_comm p q]
    congr 2
    ring
  rw [e] at k
  refine (mul_le_mul k (hB s) (norm_nonneg _) (mul_nonneg K.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq ?_
  ring

/-! ### The annealed multiplier bound -/

lemma continuous_filterFn {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (E δ : ℝ) : Continuous (filterFn χ E δ) :=
  Complex.continuous_ofReal.comp (hχ.continuous.comp (by fun_prop))

/-- Where the filter does not vanish, the spectral variable is within `δ L` of the centre. -/
lemma abs_le_of_filterFn_ne_zero {χ : ℝ → ℝ} {L E δ s : ℝ} (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ)
    (h : filterFn χ E δ s ≠ 0) : |s - E| ≤ δ * L := by
  have h1 : χ ((s - E) / δ) ≠ 0 := fun k => h (by rw [filterFn, k, Complex.ofReal_zero])
  have h2 := abs_le.2 (hs (subset_tsupport _ h1))
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at h2
  rwa [mul_comm]

lemma compact_filterFn {χ : ℝ → ℝ} {L E δ : ℝ} (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ) :
    HasCompactSupport (filterFn χ E δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := E - δ * L) (b := E + δ * L)) fun s hs' => ?_
  by_contra h
  have k := abs_le.1 (abs_le_of_filterFn_ne_zero hs hδ h)
  exact hs' ⟨by linarith only [k.1], by linarith only [k.2]⟩

/-- **The multiplier bound** (20.5) for the chosen calculus, weighted and unweighted. -/
lemma column_bound (hCol : QD.IncrementsColumns.Stmt) (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (Lb : ℝ) (k : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 1 ≤ M ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ x₀ : Site,
      ∀ (χ : ℝ → ℝ) (E δ K : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-Lb) Lb → 0 < δ → δ ≤ 1 →
        (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
        ∫⁻ A : Mat M, mass (wk k x₀) x₀ (psi A (filterFn χ E δ)) ∂hamLaw M cf ≤
            ENNReal.ofReal (C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ))) ∧
          ∫⁻ A : Mat M, mass (fun _ => 1) x₀ (psi A (filterFn χ E δ)) ∂hamLaw M cf ≤
            ENNReal.ofReal (C * K ^ 2 * δ) := by
  obtain ⟨M₁, h₁⟩ := hCol cstar hc0 hc1 a b ha hab hb Lb k
  obtain ⟨M₂, h₂⟩ := hCol cstar hc0 hc1 a b ha hab hb Lb 0
  refine ⟨max (max M₁ M₂) 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨C₁, g₁⟩ := h₁ M (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
  obtain ⟨C₂, g₂⟩ := h₂ M (((le_max_right _ _).trans (le_max_left _ _)).trans hM)
  refine ⟨hM1, |C₁| + |C₂|, add_nonneg (abs_nonneg _) (abs_nonneg _),
    fun cf hcf hdeg x₀ χ E δ K hχ hs hδ hδ1 hbulk hK => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hae : ∀ᵐ A ∂hamLaw M cf, UnboundedSpectral.IsBorelCalculus (hamOp A).closure (psi A) :=
    (QD.Lib.GoodAe.ae_good_hamLaw hPC hc0 hc1 hcf hdeg hM1).mono fun A g => psi_calc g
  have conv : ∀ (wt : Site → ℝ), (∀ x, 0 ≤ wt x) → ∀ B : ℝ,
      (let s : Mat M → Site → ℝ := fun A x => wt x * hsNorm (siteBlock M (psi A (filterFn χ E δ)) x x₀) ^ 2
      (∀ᵐ A ∂hamLaw M cf, Summable (s A)) ∧ Integrable (fun A => (M : ℝ)⁻¹ * ∑' x, s A x) (hamLaw M cf) ∧
        ∫ A, (M : ℝ)⁻¹ * ∑' x, s A x ∂hamLaw M cf ≤ B) →
      ∫⁻ A : Mat M, mass wt x₀ (psi A (filterFn χ E δ)) ∂hamLaw M cf ≤ ENNReal.ofReal B := by
    intro wt hwt B h
    obtain ⟨hsum, hint, hle⟩ := h
    have hn : ∀ (A : Mat M) (x : Site), 0 ≤ wt x * hsNorm (siteBlock M (psi A (filterFn χ E δ)) x x₀) ^ 2 :=
      fun A x => mul_nonneg (hwt x) (sq_nonneg _)
    have e : ∫⁻ A : Mat M, mass wt x₀ (psi A (filterFn χ E δ)) ∂hamLaw M cf = ∫⁻ A : Mat M,
        ENNReal.ofReal ((M : ℝ)⁻¹ * ∑' x, wt x * hsNorm (siteBlock M (psi A (filterFn χ E δ)) x x₀) ^ 2)
          ∂hamLaw M cf := by
      refine lintegral_congr_ae (hsum.mono fun A hA => ?_)
      dsimp only
      rw [mass, ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)), ENNReal.ofReal_tsum_of_nonneg (hn A) hA]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun A => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (tsum_nonneg (hn A)))]
    exact ENNReal.ofReal_le_ofReal hle
  have hC₁ : C₁ ≤ |C₁| + |C₂| := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hC₂ : C₂ ≤ |C₁| + |C₂| := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  constructor
  · have k1 := (g₁ cf hcf hdeg psi hae x₀).2 χ E δ K hχ hs hδ hδ1 hbulk (fun i hi θ => hK i (by
      split_ifs at hi with h0
      · omega
      · exact hi) θ)
    refine (conv (wk k x₀) (fun x => zero_le_one.trans (one_le_wk k x₀ x)) _ k1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    split_ifs with h0
    · subst h0
      have hd : δ ≤ δ ^ (1 / 2 - ((0 : ℕ) : ℝ)) := by
        have m := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show (1 / 2 - ((0 : ℕ) : ℝ)) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at m
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)) hd hδ.le
        (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)) (Real.rpow_nonneg hδ.le _)
  · have k2 := (g₂ cf hcf hdeg psi hae x₀).2 χ E δ K hχ hs hδ hδ1 hbulk (fun i hi θ => hK i (by
      rw [ite_eq_left rfl] at hi
      omega) θ)
    have e : (fun x : Site => (1 + Site.norm (x - x₀)) ^ (2 * 0)) = fun _ => (1 : ℝ) := by
      funext x
      rw [mul_zero, pow_zero]
    have k3 := conv (fun _ => 1) (fun _ => zero_le_one) (C₂ * K ^ 2 * δ) (by
      simp only [ite_eq_left, mul_zero, pow_zero] at k2
      exact k2)
    exact k3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)) hδ.le))

/-! ### The average over the time window -/

/-- Plancherel in time for one entry of `e^{-ivH} F(H)`. -/
lemma entry_window (hA : BorelCalculusAlgebra.Stmt) (hF : BorelCalculusFourier.Stmt) {T' : ℝ} (hT : 0 < T')
    {F : ℝ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) (h : Mat M) (a b : Site × Fin M) :
    ∫⁻ v in Set.Icc (-T') T', ‖ent (psi h (esym v * F)) a b‖ₑ ^ 2 ≤ ENNReal.ofReal (8 * π * T' ^ 2) *
      ∫⁻ l : ℝ, ‖ent (psi h ((fun s => (tf (T' * (s - l)) : ℂ)) * F)) a b‖ₑ ^ 2 := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  swap
  · simp only [ent, psi_bad g, zero_apply, inner_zero_right, enorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, lintegral_zero, mul_zero, le_refl]
  have hFb := bdd_of_compact hFc hFs
  set ψ : Hil M := psi h F (basisVec b.1 b.2) with hψ
  set u : ℝ → ℂ := fun v => ent (psi h (esym v * F)) a b with hu
  have hus : ∀ v, psi h (esym v * F) (basisVec b.1 b.2) = psi h (esym v) ψ := fun v => by
    rw [← psi_mul hA (bdd_esym v) hFb]
    rfl
  have hev : Continuous fun v : ℝ => psi h (esym v * F) := by
    obtain ⟨L, hL0, hL⟩ := exists_lip_esym hFc hFs
    exact continuous_psi_family hA (g := fun v => esym v * F)
      (fun v => bdd_of_compact ((continuous_esym v).mul hFc) hFs.mul_left) hL0 hL h
  have huc : Continuous u := continuous_const.inner (hev.clm_apply continuous_const)
  have hub : ∀ v, ‖u v‖ ≤ ‖ψ‖ := fun v => by
    change ‖⟪basisVec a.1 a.2, psi h (esym v * F) (basisVec b.1 b.2)⟫_ℂ‖ ≤ ‖ψ‖
    rw [hus]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_basisVec, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _)
      (psi_norm hA (continuous_esym v).measurable zero_le_one (fun s => (QD.Lib.PhaseNorm.norm_phase v s).le) h)
  refine (window_bound hT huc hub).trans_eq ?_
  congr 1
  refine lintegral_congr fun l => ?_
  congr 2
  set gl : ℝ → ℂ := fun v => Complex.exp (Complex.I * v * l) * wfun T' v with hgl
  have hgi : Integrable gl := by
    refine (integrable_wfun hT).bdd_mul (c := 1) ((by fun_prop : Continuous fun v : ℝ =>
      Complex.exp (Complex.I * v * l)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    have e : Complex.I * v * l = ((v * l : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hsym : (fun s => (tf (T' * (s - l)) : ℂ)) = fun s : ℝ => ∫ v, gl v * Complex.exp (-(Complex.I * v * s)) :=
    funext fun s => tf_eq_integral hT l s
  have htfb : Bdd fun s => (tf (T' * (s - l)) : ℂ) := by
    obtain ⟨B, hB⟩ := hasCompactSupport_tf.exists_bound_of_continuous contDiff_tf.continuous
    refine ⟨(Complex.continuous_ofReal.comp (contDiff_tf.continuous.comp (by fun_prop))).measurable, B,
      fun s => ?_⟩
    rw [Complex.norm_real]
    exact hB _
  have key := hF (Hil M) _ _ (psi_calc g) gl hgi ψ
  rw [← hsym] at key
  have hint : Integrable fun v => gl v • psi h (esym v) ψ := by
    have hc : Continuous fun v => psi h (esym v) ψ := by
      have e : (fun v => psi h (esym v) ψ) = fun v => psi h (esym v * F) (basisVec b.1 b.2) :=
        funext fun v => (hus v).symm
      rw [e]
      exact hev.clm_apply continuous_const
    refine (hgi.norm.mul_const ‖ψ‖).mono' (hgi.aestronglyMeasurable.smul hc.aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _)
      (psi_norm hA (continuous_esym v).measurable zero_le_one (fun s => (QD.Lib.PhaseNorm.norm_phase v s).le) h)
  have e1 : psi h ((fun s => (tf (T' * (s - l)) : ℂ)) * F) (basisVec b.1 b.2) =
      ∫ v, gl v • psi h (esym v) ψ := by
    rw [← psi_mul hA htfb hFb]
    exact key
  change ∫ v, gl v * u v = ⟪basisVec a.1 a.2, psi h _ (basisVec b.1 b.2)⟫_ℂ
  rw [e1, ← integral_inner hint]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [inner_smul_right, ← hus]
  rfl

lemma exists_tf_bound (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ n, ∀ θ, |iteratedDeriv j tf θ| ≤ A := by
  have h : ∀ j, ∃ C : ℝ, ∀ θ, ‖iteratedDeriv j tf θ‖ ≤ C := by
    intro j
    have k : ContDiff ℝ ∞ (iteratedDeriv j tf) ∧ HasCompactSupport (iteratedDeriv j tf) := by
      induction j with
      | zero => exact ⟨by rw [iteratedDeriv_zero]; exact contDiff_tf,
          by rw [iteratedDeriv_zero]; exact hasCompactSupport_tf⟩
      | succ j ih =>
        rw [iteratedDeriv_succ]
        exact ⟨ih.1.deriv' (n := ∞), ih.2.deriv⟩
    exact k.2.exists_bound_of_continuous k.1.continuous
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (n + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j hj θ => ?_⟩
  exact ((Real.norm_eq_abs _).symm.le.trans (hC j θ)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))

end QD.IncrementsTime
