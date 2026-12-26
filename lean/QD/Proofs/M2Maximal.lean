module

public import QD.Statements.M2.M2Maximal
public import QD.Statements.M2.M2DilationClaim
public import QD.Statements.M2.M2VarianceClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Lib.Ito
public import QD.Lib.TimeIntegral
public import QD.Proofs.M2Maximal.TraceExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lemma 6.6: the maximal inequality

Itô's formula for `exp (-u²/(2v₀) - λ²/2 ∫ 𝒱(B)) Tr exp (λ 𝒟(I - I_{s₀}))`, `λ = u/v₀`, and Ville's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory NormedSpace QD.Lib.TimeIntegral
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M2Maximal

section Matrices

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The dilation as a real linear map. -/
def dilationL : Matrix m n ℂ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℂ where
  toFun := dilation
  map_add' A B := by
    simp [dilation, Matrix.fromBlocks_add, Matrix.conjTranspose_add]
  map_smul' a A := by
    simp [dilation, Matrix.fromBlocks_smul, Matrix.conjTranspose_smul]

/-- The trace exponential of `λ H` dominates the exponential of `λ` times the top eigenvalue of `H`. -/
lemma exp_le_trRe_exp {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {l u : ℝ} (hl : 0 ≤ l) (hu : 0 < u) (h : u ≤ ⨆ i, hH.eigenvalues i) :
    Real.exp (l * u) ≤ trRe (exp (l • H)) := by
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Real.iSup_of_isEmpty] at h
    exact absurd h (not_le.2 hu)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hH.eigenvalues)
  have e : l • H = conjU hH.eigenvectorUnitary (Matrix.diagonal fun i => ((l * hH.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs => rw [eq_conjU_diagonal hH]
    rw [← map_smul, ← Matrix.diagonal_smul]
    congr 2
    funext j
    rw [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  rw [e, exp_conjU, trRe_conjU, exp_diagonal_ofReal, trRe_apply]
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re]
  refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hi ▸ h) hl)) ?_
  exact Finset.single_le_sum (f := fun j => Real.exp (l * hH.eigenvalues j))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

end Matrices

section State

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The state `(λ, c, a, y)`. -/
abbrev State : Type := ℝ × ℝ × ℝ × Matrix ι ι ℂ

variable {ι}

/-- `exp (-c - λ²a/2) Tr exp (λ y)`. -/
noncomputable def weight (p : State ι) : ℝ := Real.exp (-p.2.1 - p.1 ^ 2 / 2 * p.2.2.1)

noncomputable def phi (p : State ι) : ℝ := weight p * trRe (exp (p.1 • p.2.2.2))

lemma contDiff_phi : ContDiff ℝ 2 (phi : State ι → ℝ) := by
  have hy : ContDiff ℝ 2 fun p : State ι => p.1 • p.2.2.2 :=
    contDiff_fst.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  refine ContDiff.mul ?_ ((trRe (ι := ι)).contDiff.comp (contDiff_matExp.comp hy))
  refine Real.contDiff_exp.comp (ContDiff.sub (contDiff_fst.comp contDiff_snd).neg (ContDiff.mul ?_ ?_))
  · exact (contDiff_fst.pow 2).div_const 2
  · exact contDiff_fst.comp (contDiff_snd.comp contDiff_snd)

lemma fderiv_phi_eq {p v : State ι} {d : ℝ} (h : HasDerivAt (fun t : ℝ => phi (p + t • v)) d 0) :
    fderiv ℝ phi p v = d := by
  have hp : HasFDerivAt (phi : State ι → ℝ) (fderiv ℝ phi p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_phi.differentiable two_ne_zero) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (hp.comp_hasDerivAt (0 : ℝ) hl).unique (show HasDerivAt (phi ∘ fun t : ℝ => p + t • v) d 0 from h)

lemma fderiv_phi_time (p : State ι) (v : ℝ) :
    fderiv ℝ phi p (0, 0, v, 0) = weight p * (-(p.1 ^ 2 / 2) * v) * trRe (exp (p.1 • p.2.2.2)) := by
  refine fderiv_phi_eq ?_
  have e : (fun t : ℝ => phi (p + t • ((0, 0, v, 0) : State ι))) = fun t =>
      Real.exp (-p.2.1 - p.1 ^ 2 / 2 * (p.2.2.1 + t * v)) * trRe (exp (p.1 • p.2.2.2)) := by
    funext t
    simp [phi, weight]
  rw [e]
  have h := (((((hasDerivAt_id (0 : ℝ)).mul_const v).const_add p.2.2.1).const_mul (p.1 ^ 2 / 2)).const_sub
    (-p.2.1)).exp.mul_const (trRe (exp (p.1 • p.2.2.2)))
  refine h.congr_deriv ?_
  simp [weight]

lemma fderiv_phi_space (p : State ι) (Z : Matrix ι ι ℂ) :
    fderiv ℝ phi p (0, 0, 0, Z) = weight p * p.1 * trRe (exp (p.1 • p.2.2.2) * Z) := by
  refine fderiv_phi_eq ?_
  have e : (fun t : ℝ => phi (p + t • ((0, 0, 0, Z) : State ι))) = fun t =>
      weight p * trRe (exp (p.1 • p.2.2.2 + t • (p.1 • Z))) := by
    funext t
    simp [phi, weight, smul_add, smul_comm t p.1]
  rw [e]
  refine ((hasDerivAt_trRe_exp _ _).const_mul _).congr_deriv ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]

lemma fderiv2_phi_space (p : State ι) (Z : Matrix ι ι ℂ) :
    fderiv ℝ (fderiv ℝ phi) p (0, 0, 0, Z) (0, 0, 0, Z)
      = weight p * p.1 ^ 2 * trRe (fderiv ℝ exp (p.1 • p.2.2.2) Z * Z) := by
  set w : State ι := (0, 0, 0, Z) with hw
  have hd : DifferentiableAt ℝ (fderiv ℝ (phi : State ι → ℝ)) p :=
    ((contDiff_phi.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have h2 : HasFDerivAt (fun q : State ι => fderiv ℝ phi q w) (fderiv ℝ (fun q : State ι => fderiv ℝ phi q w) p)
      (p + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact h1.differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h3 := h2.comp_hasDerivAt (0 : ℝ) hl
  have e : ((fun q : State ι => fderiv ℝ phi q w) ∘ fun t : ℝ => p + t • w) = fun t =>
      weight p * p.1 * (trRe.comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip Z))
        (exp (p.1 • p.2.2.2 + t • (p.1 • Z))) := by
    funext t
    rw [Function.comp_apply, hw, fderiv_phi_space]
    simp [weight, smul_add, smul_comm t p.1]
  rw [e] at h3
  have h4 := ((trRe.comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip Z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_matExp_line (p.1 • p.2.2.2) (p.1 • Z))).const_mul (weight p * p.1)
  have h5 := h3.unique h4
  have h6 := DFunLike.congr_fun h1.fderiv w
  rw [h5] at h6
  simp only [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, ContinuousLinearMap.comp_zero, zero_add] at h6
  rw [← h6]
  ring

end State

section Processes

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A quantity known at `s₀`, switched on at time `s₀`, is progressive. -/
lemma progressive_from {f : Ω → ℝ} {s₀ : ℝ≥0} (hf : Measurable[ℱ s₀] f) :
    IsStronglyProgressive ℱ fun t ω => if s₀ ≤ t then f ω else 0 := by
  intro i
  refine Measurable.stronglyMeasurable ?_
  by_cases h : s₀ ≤ i
  · have hf' : Measurable[ℱ i] f := hf.mono (ℱ.mono h) le_rfl
    let : MeasurableSpace Ω := ℱ i
    refine Measurable.ite ?_ (hf'.comp measurable_snd) measurable_const
    exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  · have e : (fun p : Set.Iic i × Ω => if s₀ ≤ (p.1 : ℝ≥0) then f p.2 else 0) = fun _ => 0 :=
      funext fun p => ite_eq_right fun hp => h (hp.trans p.1.2)
    rw [e]
    exact measurable_const

lemma measurable_path {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) (ω : Ω) : StronglyMeasurable fun t => X t ω := by
  refine stronglyMeasurable_of_tendsto Filter.atTop (f := fun (k : ℕ) t => X (min t k) ω) (fun k => ?_) ?_
  · let : MeasurableSpace Ω := ℱ k
    exact (hX k).comp_measurable ((measurable_id.min measurable_const).subtype_mk.prodMk
      (measurable_const (a := ω)) : Measurable fun t : ℝ≥0 => ((⟨min t k, min_le_right _ _⟩ : Set.Iic (k : ℝ≥0)), ω))
  · refine tendsto_pi_nhds.2 fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ⌈t⌉₊] with k hk
    rw [min_eq_left ((Nat.le_ceil t).trans (Nat.cast_le.2 hk))]

lemma stronglyMeasurable_family {α κ E : Type*} [MeasurableSpace α] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E]
    {f : κ → α → E} (hf : ∀ i, StronglyMeasurable (f i)) : StronglyMeasurable fun x i => f i x := by
  have e : (fun x i => f i x) = fun x => ∑ i, Pi.single (M := fun _ => E) i (f i x) :=
    funext fun x => (Finset.univ_sum_single fun i => f i x).symm
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (continuous_single (A := fun _ : κ => E) i).comp_stronglyMeasurable (hf i)

end Processes

/-- **Lemma 6.6**. -/
theorem proof : QD.M2DilationClaim.Stmt → QD.M2VarianceClaim.Stmt → QD.ItoFormula.Stmt →
    QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt → QD.M2Maximal.Stmt := by
  intro hdil _ hIto _ hville Ω mΩ P ℱ κ _ W hW m n _ _ _ _ B I hI s₀ s₁ b v₀ hs _ hv hvpos hb u hu hupos A hA
  classical
  -- the integrand is progressive
  have hBprog : ∀ i, IsStronglyProgressive ℱ (B i) := by
    intro i t
    let e := Module.finBasis ℝ (Matrix m n ℂ)
    have hsum : (fun p : Set.Iic t × Ω => B i p.1 p.2) = fun p => ∑ j, e.coord j (B i p.1 p.2) • e j :=
      funext fun p => (e.sum_repr _).symm
    rw [hsum]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ => ((hI (e.coord j)).1 i t).smul_const (e j)
  set V : ℝ≥0 → Ω → ℝ := fun s ω => familyVariance (fun i => B i s ω) with hVdef
  have hVcont : Continuous fun M : κ → Matrix m n ℂ => familyVariance M := by
    change Continuous fun M : κ → Matrix m n ℂ => max ‖∑ i, M i * (M i)ᴴ‖ ‖∑ i, (M i)ᴴ * M i‖
    fun_prop
  have hVnn : ∀ s ω, 0 ≤ V s ω := fun s ω => le_max_of_le_left (norm_nonneg _)
  set g : ℝ≥0 → Ω → ℝ := fun s ω => (Set.Icc s₀ s₁).indicator (fun s => V s ω) s with hgdef
  have hgprog : IsStronglyProgressive ℱ g := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have h1 : StronglyMeasurable fun p : Set.Iic t × Ω => V p.1 p.2 :=
      hVcont.comp_stronglyMeasurable (stronglyMeasurable_family fun i => hBprog i t)
    have hset : MeasurableSet {p : Set.Iic t × Ω | (p.1 : ℝ≥0) ∈ Set.Icc s₀ s₁} :=
      (measurable_subtype_coe.comp measurable_fst) measurableSet_Icc
    exact h1.indicator hset
  set a : ℝ≥0 → Ω → ℝ := fun t ω => timeIntegral (fun s => g s ω) 0 t with hadef
  obtain ⟨av, havprog, hav⟩ := QD.Lib.Ito.exists_progressive_version (stronglyAdapted_timeIntegral hgprog)
  -- integrability of the variance
  have hgood : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume 0 t) ∧
      (∀ t, s₀ ≤ t → t ≤ s₁ → a t ω = timeIntegral (fun s => g s ω) s₀ t ∧ a t ω ≤ v₀ ω) ∧ a s₀ ω = 0 := by
    filter_upwards [hb] with ω hω
    obtain ⟨hbi, hbv, hVb⟩ := hω
    have hss : (s₀ : ℝ) ≤ s₁ := NNReal.coe_le_coe.2 hs
    have hmeas : Measurable fun s : ℝ => V s.toNNReal ω :=
      (hVcont.comp_stronglyMeasurable (stronglyMeasurable_family fun i =>
        measurable_path (hBprog i) ω)).measurable.comp measurable_real_toNNReal
    have hmem : ∀ s : ℝ, s ∈ Set.Icc (s₀ : ℝ) s₁ → s₀ ≤ s.toNNReal ∧ s.toNNReal ≤ s₁ := fun s hsm =>
      ⟨Real.le_toNNReal_iff_coe_le (s₀.coe_nonneg.trans hsm.1) |>.2 hsm.1, Real.toNNReal_le_iff_le_coe.2 hsm.2⟩
    have hVint : IntervalIntegrable (fun s : ℝ => V s.toNNReal ω) volume s₀ s₁ := by
      refine hbi.mono_fun' hmeas.aestronglyMeasurable ?_
      rw [Set.uIoc_of_le hss]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hsm => ?_
      have h := hmem s (Set.Ioc_subset_Icc_self hsm)
      change ‖V s.toNNReal ω‖ ≤ b s.toNNReal ω
      rw [Real.norm_of_nonneg (hVnn _ _)]
      exact hVb _ h.1 h.2
    have hG : Integrable ((Set.Icc (s₀ : ℝ) s₁).indicator fun s => V s.toNNReal ω) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hss).1 hVint).integrable_indicator measurableSet_Icc
    have hgG : ∀ s : ℝ, 0 < s → g s.toNNReal ω = (Set.Icc (s₀ : ℝ) s₁).indicator (fun s => V s.toNNReal ω) s := by
      intro s h0
      have hiff : s.toNNReal ∈ Set.Icc s₀ s₁ ↔ s ∈ Set.Icc (s₀ : ℝ) s₁ := by
        rw [Set.mem_Icc, Set.mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h0.le]
      by_cases h : s ∈ Set.Icc (s₀ : ℝ) s₁
      · simp only [g, Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
      · simp only [g, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]
    have hgi : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume 0 t := by
      intro t
      refine (hG.intervalIntegrable (a := 0) (b := t)).congr fun s hsm => ?_
      rw [Set.uIoc_of_le t.coe_nonneg] at hsm
      exact (hgG s hsm.1).symm
    have h0 : a s₀ ω = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [Measure.ae_ne volume (s₀ : ℝ)] with s hne hsm
      rw [NNReal.coe_zero, Set.uIoc_of_le s₀.coe_nonneg] at hsm
      rw [hgG s hsm.1, Set.indicator_of_notMem]
      exact fun h => hne (le_antisymm hsm.2 h.1)
    refine ⟨hgi, fun t ht ht1 => ?_, h0⟩
    have e1 : a t ω = timeIntegral (fun s => g s ω) s₀ t := by
      have h := intervalIntegral.integral_interval_sub_left (hgi t) (hgi s₀)
      change a t ω - a s₀ ω = timeIntegral (fun s => g s ω) s₀ t at h
      rwa [h0, sub_zero] at h
    refine ⟨e1, ?_⟩
    have htt : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    have e2 : timeIntegral (fun s => g s ω) s₀ t = ∫ s in (s₀ : ℝ)..t, V s.toNNReal ω := by
      refine intervalIntegral.integral_congr fun s hsm => ?_
      rw [Set.uIcc_of_le htt] at hsm
      have h := hmem s ⟨hsm.1, hsm.2.trans (NNReal.coe_le_coe.2 ht1)⟩
      exact Set.indicator_of_mem (s := Set.Icc s₀ s₁) h _
    have e3 : ∫ s in (s₀ : ℝ)..t, V s.toNNReal ω ≤ ∫ s in (s₀ : ℝ)..s₁, V s.toNNReal ω :=
      intervalIntegral.integral_mono_interval le_rfl htt (NNReal.coe_le_coe.2 ht1)
        (ae_of_all _ fun _ => hVnn _ _) hVint
    have e4 : ∫ s in (s₀ : ℝ)..s₁, V s.toNNReal ω ≤ timeIntegral (fun s => b s ω) s₀ s₁ := by
      refine intervalIntegral.integral_mono_on hss hVint hbi fun s hsm => ?_
      have h := hmem s hsm
      exact hVb _ h.1 h.2
    rw [e1, e2]
    exact e3.trans (e4.trans hbv)
  -- the state process
  set lam : Ω → ℝ := fun ω => u ω / v₀ ω with hlam
  set c : Ω → ℝ := fun ω => u ω ^ 2 / (2 * v₀ ω) with hc
  have hlamm : Measurable[ℱ s₀] lam := hu.div hv
  have hcm : Measurable[ℱ s₀] c := (hu.pow_const 2).div (hv.const_mul 2)
  obtain ⟨J, hJprog, hJ⟩ := QD.Lib.Ito.exists_progressive_version (QD.Lib.Ito.stronglyAdapted_of_isItoIntegral hI)
  set Y : ℝ≥0 → Ω → Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    fun t ω => dilationL (J t ω - stoppedProcess J (fun _ => (s₀ : WithTop ℝ≥0)) t ω) with hYdef
  have hYprog : IsStronglyProgressive ℱ Y := by
    intro t
    have hst : IsStoppingTime ℱ fun _ : Ω => (s₀ : WithTop ℝ≥0) := isStoppingTime_const ℱ s₀
    exact (LinearMap.toContinuousLinearMap (dilationL (m := m) (n := n))).continuous.comp_stronglyMeasurable
      ((hJprog t).sub (hJprog.stoppedProcess hst t))
  have hstop : ∀ (t : ℝ≥0) ω, s₀ ≤ t → stoppedProcess J (fun _ => (s₀ : WithTop ℝ≥0)) t ω = J s₀ ω := by
    intro t ω ht
    rw [stoppedProcess_eq_of_ge]
    · rfl
    · exact WithTop.coe_le_coe.2 ht
  set X : ℝ≥0 → Ω → State (m ⊕ n) :=
    fun t ω => (if s₀ ≤ t then lam ω else 0, if s₀ ≤ t then c ω else 0, av t ω, Y t ω) with hXdef
  have hXprog : IsStronglyProgressive ℱ X := fun t =>
    (progressive_from hlamm t).prodMk ((progressive_from hcm t).prodMk ((havprog t).prodMk (hYprog t)))
  let L : Matrix m n ℂ →ₗ[ℝ] State (m ⊕ n) :=
    (LinearMap.inr ℝ ℝ _).comp ((LinearMap.inr ℝ ℝ _).comp ((LinearMap.inr ℝ ℝ _).comp dilationL))
  have hLapp : ∀ Z, L Z = (0, 0, 0, dilationL Z) := fun _ => rfl
  have hN := QD.Lib.Ito.isItoIntegral_linearMap hI L
  set D : ℝ≥0 → Ω → State (m ⊕ n) := fun s ω => (0, 0, g s ω, 0) with hDdef
  let G : ℝ →L[ℝ] State (m ⊕ n) := (ContinuousLinearMap.inr ℝ ℝ _).comp
    ((ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inl ℝ ℝ (Matrix (m ⊕ n) (m ⊕ n) ℂ)))
  have hDG : ∀ s ω, D s ω = G (g s ω) := fun _ _ => rfl
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ t := by
    filter_upwards [hgood] with ω hω t
    have h := (hω.1 s₀).symm.trans (hω.1 t)
    exact ⟨G.integrable_comp h.1, G.integrable_comp h.2⟩
  have hcontI := QD.Lib.Ito.ae_continuous_of_isItoIntegral hI
  have hacont : ∀ᵐ ω ∂P, ∀ t, av t ω = a t ω := by
    filter_upwards [hgood] with ω hω
    refine hav ω ?_
    have hint : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume x y := by
      intro x y hx hy
      have h1 := hω.1 x.toNNReal
      have h2 := hω.1 y.toNNReal
      rw [Real.coe_toNNReal _ hx] at h1
      rw [Real.coe_toNNReal _ hy] at h2
      exact h1.symm.trans h2
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hle : t ≤ t + 1 := le_self_add
    have hon : ContinuousOn (fun r : ℝ => ∫ s in (0 : ℝ)..r, g s.toNNReal ω) (Set.uIcc (0 : ℝ) (t + 1 : ℝ≥0)) :=
      intervalIntegral.continuousOn_primitive_interval' (hω.1 (t + 1)) Set.left_mem_uIcc
    rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hon
    have hon' : ContinuousOn (fun r : ℝ≥0 => a r ω) (Set.Iic (t + 1)) :=
      hon.comp NNReal.continuous_coe.continuousOn fun r hr => ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩
    exact hon'.continuousAt (Iic_mem_nhds (lt_add_one t))
  set τ : Ω → WithTop ℝ≥0 := fun _ => (s₁ : WithTop ℝ≥0) with hτdef
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ s₁
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (L (I t ω) - L (I s₀ ω)) + timeIntegral (fun s => D s ω) s₀ t ∧ X t ω ∈ Set.univ := by
    filter_upwards [hgood, hcontI, hacont] with ω hω hIc ha t ht htτ
    have ht1 : t ≤ s₁ := WithTop.coe_le_coe.1 htτ
    refine ⟨?_, Set.mem_univ _⟩
    have hint : timeIntegral (fun s => D s ω) s₀ t = G (timeIntegral (fun s => g s ω) s₀ t) :=
      G.intervalIntegral_comp_comm ((hω.1 s₀).symm.trans (hω.1 t))
    rw [hint, ← (hω.2.1 t ht ht1).1]
    have hGa : ∀ r : ℝ, G r = (0, 0, r, 0) := fun _ => rfl
    have hY0 : Y s₀ ω = 0 := by
      simp only [Y, hstop s₀ ω le_rfl, sub_self, map_zero]
    have hYt : Y t ω = dilationL (I t ω) - dilationL (I s₀ ω) := by
      simp only [Y, hstop t ω ht, hJ ω hIc, map_sub]
    simp only [X, hLapp, hGa, ite_eq_left ht, ite_eq_left (le_refl s₀), ha, hω.2.2, hY0, hYt, Prod.mk_sub_mk,
      Prod.mk_add_mk, sub_self, add_zero, zero_add]
  obtain ⟨Nφ, hNφ, hform⟩ := hIto Ω mΩ P ℱ κ W hW (State (m ⊕ n)) ℝ Set.univ phi isOpen_univ
    contDiff_phi.contDiffOn s₀ τ hτ X _ _ D hXprog hN hDint hdec
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => phi (X t ω) with hZdef
  set drift : ℝ≥0 → Ω → ℝ := fun s ω => fderiv ℝ phi (X s ω) (D s ω) +
    (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ phi) (X s ω) (L (B i s ω)) (L (B i s ω)) with hdrift
  have hZm : Measurable[ℱ s₀] (Z s₀) :=
    ((contDiff_phi (ι := m ⊕ n)).continuous.comp_stronglyMeasurable (hXprog.stronglyAdapted s₀)).measurable
  have hdrift_le : ∀ (t : ℝ≥0) ω, s₀ ≤ t → t ≤ s₁ → drift t ω ≤ 0 := by
    intro t ω ht ht1
    have hg : g t ω = V t ω := Set.indicator_of_mem (s := Set.Icc s₀ s₁) ⟨ht, ht1⟩ _
    set p := X t ω with hp
    have hYh : (p.1 • p.2.2.2).IsHermitian :=
      (((hdil m n).1 _).1 : (Y t ω).IsHermitian).smul (IsSelfAdjoint.all _)
    have h2 : ∀ i, fderiv ℝ (fderiv ℝ phi) p (L (B i t ω)) (L (B i t ω))
        ≤ weight p * p.1 ^ 2 * trRe (exp (p.1 • p.2.2.2) * (dilation (B i t ω) * dilation (B i t ω))) := by
      intro i
      rw [hLapp, fderiv2_phi_space]
      exact mul_le_mul_of_nonneg_left (secondDeriv_le hYh ((hdil m n).1 _).1)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have h3 : trRe (exp (p.1 • p.2.2.2) * ∑ i, dilation (B i t ω) * dilation (B i t ω))
        ≤ V t ω * trRe (exp (p.1 • p.2.2.2)) :=
      trRe_exp_mul_le hYh (le_of_eq ((hdil m n).2 κ fun i => B i t ω))
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h3
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg p.1) : 0 ≤ weight p * p.1 ^ 2))
    have h1 : fderiv ℝ phi p (D t ω)
        = weight p * (-(p.1 ^ 2 / 2) * V t ω) * trRe (exp (p.1 • p.2.2.2)) := by
      change fderiv ℝ phi p (0, 0, g t ω, 0) = _
      rw [fderiv_phi_time, hg]
    simp only [drift, ← hp, h1, smul_eq_mul]
    linarith
  have hNφ' : IsItoIntegralReal P ℱ W _ Nφ := hNφ LinearMap.id
  have hsτ : (s₀ : WithTop ℝ≥0) ≤ s₁ := WithTop.coe_le_coe.2 hs
  have hsuper : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z s₀ ω + (Nφ t ω - Nφ s₀ ω) + timeIntegral (fun s => drift s ω) s₀ t ∧ 0 ≤ Z t ω ∧
        drift t ω ≤ 0 := by
    filter_upwards [hform] with ω hω t ht htτ
    have h0 : Nφ s₀ ω = 0 := by
      have h := hω s₀ le_rfl hsτ
      rw [show timeIntegral _ s₀ s₀ = (0 : ℝ) from intervalIntegral.integral_same, add_zero] at h
      exact left_eq_add.1 h
    refine ⟨?_, ?_, hdrift_le t ω ht (WithTop.coe_le_coe.1 htτ)⟩
    · rw [h0, sub_zero]
      exact hω t ht htτ
    · refine mul_nonneg (Real.exp_pos _).le ?_
      have hh : (((X t ω).1 • (X t ω).2.2.2)).IsHermitian :=
        (((hdil m n).1 _).1 : (Y t ω).IsHermitian).smul (IsSelfAdjoint.all _)
      rw [trRe_exp_eq_sum hh]
      exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hmain := hville Ω mΩ P ℱ κ W hW s₀ τ hτ Z _ Nφ drift hZm hNφ' hsuper A hA 1 one_pos
  rw [inv_one, ENNReal.ofReal_one, one_mul] at hmain
  have hbound : ∫⁻ ω in A, ENNReal.ofReal (Z s₀ ω) ∂P = ∫⁻ ω in A,
      ENNReal.ofReal ((Fintype.card m + Fintype.card n : ℝ) * Real.exp (-(u ω ^ 2) / (2 * v₀ ω))) ∂P := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hgood, hacont] with ω hω ha
    have hY0 : Y s₀ ω = 0 := by
      simp only [Y, hstop s₀ ω le_rfl, sub_self, map_zero]
    have h1 : trRe (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) = (Fintype.card m + Fintype.card n : ℝ) := by
      simp [trRe_apply]
    congr 1
    simp only [Z, phi, weight, X, ite_eq_left (le_refl s₀), ha, hω.2.2, hY0, smul_zero, exp_zero, h1, mul_zero,
      sub_zero]
    rw [mul_comm, neg_div]
  refine le_trans (measure_mono_ae ?_) (hmain.trans_eq hbound)
  filter_upwards [hgood, hacont, hcontI] with ω hω ha hIc
  rintro ⟨hωA, hsup⟩
  refine ⟨hωA, ?_⟩
  have hf : Continuous fun t => ‖I t ω - I s₀ ω‖ := (hIc.sub continuous_const).norm
  obtain ⟨t, htm, hmax⟩ := (isCompact_Icc (a := s₀) (b := s₁)).exists_isMaxOn (Set.nonempty_Icc.2 hs) hf.continuousOn
  have hut : u ω ≤ ‖I t ω - I s₀ ω‖ := by
    have h : (⨆ s ∈ Set.Icc s₀ s₁, ‖I s ω - I s₀ ω‖ₑ) ≤ ENNReal.ofReal ‖I t ω - I s₀ ω‖ := by
      refine iSup₂_le fun s hsm => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hmax hsm)
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (hsup.trans h)
  refine ⟨t, htm.1, WithTop.coe_le_coe.2 htm.2, ?_⟩
  have hYt : Y t ω = dilation (I t ω - I s₀ ω) := by
    simp only [Y, hstop t ω htm.1, hJ ω hIc]
    rfl
  have hH := ((hdil m n).1 (I t ω - I s₀ ω)).1
  have hlpos : 0 ≤ lam ω := (div_pos (hupos ω) (hvpos ω)).le
  have hexp := exp_le_trRe_exp hH hlpos (hupos ω) (hut.trans_eq (((hdil m n).1 _).2 hH).symm)
  have hZt : Z t ω = Real.exp (-c ω - lam ω ^ 2 / 2 * a t ω) * trRe (exp (lam ω • dilation (I t ω - I s₀ ω))) := by
    simp only [Z, phi, weight, X, ite_eq_left htm.1, ha, hYt]
  rw [hZt]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  have hav0 : a t ω ≤ v₀ ω := (hω.2.1 t htm.1 htm.2).2
  have h1 := mul_le_mul_of_nonneg_left hav0 (show 0 ≤ lam ω ^ 2 / 2 by positivity)
  have h2 : -c ω - lam ω ^ 2 / 2 * v₀ ω + lam ω * u ω = 0 := by
    have := (hvpos ω).ne'
    simp only [c, lam]
    field_simp
    ring
  linarith

end QD.M2Maximal
