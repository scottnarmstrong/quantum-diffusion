module

public import QD.Defs.M1.Matrices
public import QD.Lib.BranchRegularity.Branch
public import QD.Defs.Setting.Inputs
public import QD.Defs.M1.Transforms
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Library: the opposite-sign distance bound passes to limits

The relative norm `‖Y‖_Φ` is the least `C` with `|⟨f, Y w⟩| ≤ C ‖f‖_Φ ‖w‖_Φ`; it is lower semicontinuous in `(Φ, Y)`
(`lowerSemicontinuous_relNorm`), so a relative-norm bound passes to limits (`relNorm_le_of_tendsto`).

The distance `dist_τ` of (5.28) is a sum of two continuous terms and the relative norm of a matrix depending
continuously on `(τ, v, X, K)`, measured in the energy form `ℰ_{τ,|Δ|}`. The transform `T_τ` is continuous where
`Δ + τ v_* ≠ 0` (`tendsto_transformT`), the energy form where `|Δ| + τ > 0` (`tendsto_energyForm`), `C_τ` everywhere
(`tendsto_centredC`), and the sum is lower semicontinuous (`lowerSemicontinuous_distSum`, `le_of_tendsto_of_lsc`). So a bound
`dist_τ ≤ ε` passes to limits (`distOpp_le_of_tendsto`).

 The two files are the two sections below.
-/

@[expose] public section

namespace QD.Lib.DistOppLimit

section Semicont
open Set Filter Topology
open scoped Matrix ENNReal


variable {σ : Type*} [Fintype σ]

/-- The closed condition `|⟨f, Y w⟩| ≤ C ‖f‖_Φ ‖w‖_Φ` for one pair `f, w` and a finite `C`. -/
lemma isClosed_relNorm_ineq {C : ℝ≥0∞} (hC : C ≠ ⊤) (f w : σ → ℂ) :
    IsClosed {p : Matrix σ σ ℂ × Matrix σ σ ℂ | ‖star f ⬝ᵥ (p.2 *ᵥ w)‖ₑ ≤
      C * ENNReal.ofReal √((star f ⬝ᵥ (p.1 *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (p.1 *ᵥ w)).re)} := by
  have hv : ∀ v : σ → ℂ, Continuous fun p : Matrix σ σ ℂ × Matrix σ σ ℂ => √((star v ⬝ᵥ (p.1 *ᵥ v)).re) := fun v =>
    Real.continuous_sqrt.comp (Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)))
  have e : ∀ p : Matrix σ σ ℂ × Matrix σ σ ℂ,
      C * ENNReal.ofReal √((star f ⬝ᵥ (p.1 *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (p.1 *ᵥ w)).re) =
        C * ENNReal.ofReal (√((star f ⬝ᵥ (p.1 *ᵥ f)).re) * √((star w ⬝ᵥ (p.1 *ᵥ w)).re)) := fun p => by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
  simp only [e]
  exact isClosed_le (continuous_enorm.comp (continuous_const.dotProduct
      (continuous_snd.matrix_mulVec continuous_const)))
    ((ENNReal.continuous_const_mul hC).comp (ENNReal.continuous_ofReal.comp ((hv f).mul (hv w))))

/-- **The relative norm is lower semicontinuous** in `(Φ, Y)`. -/
theorem lowerSemicontinuous_relNorm :
    LowerSemicontinuous fun p : Matrix σ σ ℂ × Matrix σ σ ℂ => relNorm p.1 p.2 := by
  intro x y hy
  obtain ⟨y', hyy', hy'⟩ := exists_between hy
  have hy'top : y' ≠ ⊤ := ne_top_of_lt hy'
  by_contra hcon
  rw [not_eventually] at hcon
  -- frequently near `x`, `y'` is an admissible constant
  have hfreq : Filter.Frequently (fun p => ∀ f w : σ → ℂ, ‖star f ⬝ᵥ (p.2 *ᵥ w)‖ₑ ≤
      y' * ENNReal.ofReal √((star f ⬝ᵥ (p.1 *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (p.1 *ᵥ w)).re)) (𝓝 x) := by
    refine hcon.mono fun p hp => ?_
    have hlt : relNorm p.1 p.2 < y' := (not_lt.1 hp).trans_lt hyy'
    obtain ⟨C, hC, hCy⟩ := sInf_lt_iff.1 hlt
    intro f w
    refine (hC f w).trans ?_
    gcongr
  have hx : ∀ f w : σ → ℂ, ‖star f ⬝ᵥ (x.2 *ᵥ w)‖ₑ ≤
      y' * ENNReal.ofReal √((star f ⬝ᵥ (x.1 *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (x.1 *ᵥ w)).re) := by
    intro f w
    exact (isClosed_relNorm_ineq hy'top f w).mem_of_frequently_of_tendsto (hfreq.mono fun p hp => hp f w) tendsto_id
  exact (not_le.2 hy') (sInf_le hx)

/-- A relative-norm bound passes to limits. -/
theorem relNorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {Φk Yk : α → Matrix σ σ ℂ} {Φ Y : Matrix σ σ ℂ}
    (hΦ : Tendsto Φk l (𝓝 Φ)) (hY : Tendsto Yk l (𝓝 Y)) {C : ℝ≥0∞} (h : ∀ᶠ k in l, relNorm (Φk k) (Yk k) ≤ C) :
    relNorm Φ Y ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ∀ᶠ k in l, C < relNorm (Φk k) (Yk k) :=
    (hΦ.prodMk_nhds hY).eventually (lowerSemicontinuous_relNorm (Φ, Y) C hlt)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h).exists
  exact (not_le.2 hk1) hk2

end Semicont

section DistOpp
open Set Filter Topology
open scoped Matrix ENNReal Matrix.Norms.L2Operator


open QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A lower semicontinuous function bounded along a convergent sequence is bounded at the limit. -/
lemma le_of_tendsto_of_lsc {X α : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {l : Filter α} [l.NeBot] {xk : α → X} {x : X} (hx : Tendsto xk l (𝓝 x)) {C : ℝ≥0∞}
    (h : ∀ᶠ k in l, f (xk k) ≤ C) : f x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk1, hk2⟩ := ((hx.eventually (hf x C hlt)).and h).exists
  exact (not_le.2 hk1) hk2

/-- Matrix inversion is continuous at an invertible matrix. -/
lemma tendsto_inv_of_isUnit {α : Type*} {l : Filter α} {Ak : α → Matrix σ σ ℂ} {A : Matrix σ σ ℂ}
    (hA : Tendsto Ak l (𝓝 A)) (hu : IsUnit A) : Tendsto (fun k => (Ak k)⁻¹) l (𝓝 A⁻¹) := by
  have h1 : ContinuousAt Ring.inverse A := by
    obtain ⟨u, rfl⟩ := hu
    exact (contDiffAt_ringInverse ℂ (n := 1) u).continuousAt
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact h1.tendsto.comp hA

/-- `1 - S + c` is invertible for `c > 0`, `S = (1 + B)/2`, `‖B‖ ≤ 1`. -/
lemma isUnit_one_sub_add {S B : Matrix σ σ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {c : ℝ} (hc : 0 < c) :
    IsUnit (1 - S + (c : ℂ) • 1) := by
  have h := isUnit_lam_sub hSB hB (lam := 1 + (c : ℂ)) (s := 1) zero_le_one le_rfl (by
    have e : (1 + (c : ℂ)) - 1 / 2 = ((1 / 2 + c : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith)
  have e : (1 + (c : ℂ)) • (1 : Matrix σ σ ℂ) - ((1 : ℝ) : ℂ) • S = 1 - S + (c : ℂ) • 1 := by
    simp only [Complex.ofReal_one, one_smul, add_smul]
    abel
  rwa [e] at h

/-- The energy form `ℰ_{τ,a}` is continuous in `τ` where `a + τ > 0`. -/
lemma tendsto_energyForm {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    {a : ℝ} {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ)) (hpos : 0 < a + τ) :
    Tendsto (fun k => energyForm S (τk k) a) l (𝓝 (energyForm S τ a)) := by
  unfold energyForm
  have hc : Tendsto (fun k => (1 - cplx S + (((a + τk k : ℝ)) : ℂ) • (1 : Matrix σ σ ℂ))) l
      (𝓝 (1 - cplx S + ((a + τ : ℝ) : ℂ) • 1)) := by
    refine tendsto_const_nhds.add (Tendsto.smul_const ?_ _)
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add hτ)
  exact tendsto_const_nhds.mul (tendsto_inv_of_isUnit hc (isUnit_one_sub_add hSB hB hpos))

/-- The transform `T_τ = 1 + τ/(Δ + τ v_*) diag(v - v_*) 𝒬` is continuous in `(τ, v)` where `Δ + τ v_* ≠ 0`. -/
lemma tendsto_transformT (𝒬 : Matrix σ σ ℂ) {Δ vS : ℂ} {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ}
    (hτ : Tendsto τk l (𝓝 τ)) (hden : Δ + τ * vS ≠ 0) {vk : α → σ → ℂ} {v : σ → ℂ} (hv : Tendsto vk l (𝓝 v)) :
    Tendsto (fun k => transformT 𝒬 (τk k) Δ vS (vk k)) l (𝓝 (transformT 𝒬 τ Δ vS v)) := by
  unfold transformT
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hq : Tendsto (fun k => ((τk k : ℂ) / (Δ + τk k * vS))) l (𝓝 ((τ : ℂ) / (Δ + τ * vS))) :=
    hτc.div (tendsto_const_nhds.add (hτc.mul tendsto_const_nhds)) hden
  have hd : Tendsto (fun k => Matrix.diagonal (fun x => vk k x - vS) * 𝒬) l
      (𝓝 (Matrix.diagonal (fun x => v x - vS) * 𝒬)) := by
    refine Tendsto.mul_const _ ?_
    have hcd : Continuous fun w : σ → ℂ => Matrix.diagonal (fun x => w x - vS) :=
      (continuous_id.sub continuous_const).matrix_diagonal
    exact (hcd.tendsto v).comp hv
  exact tendsto_const_nhds.add (hq.smul hd)

/-- `C_τ = 𝒮ᵗ(1 - τXS)T` is continuous in `(τ, X, T)`. -/
lemma tendsto_centredC (S : Matrix σ σ ℝ) {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ}
    (hτ : Tendsto τk l (𝓝 τ)) {Xk Tk : α → Matrix σ σ ℂ} {X T : Matrix σ σ ℂ} (hX : Tendsto Xk l (𝓝 X))
    (hT : Tendsto Tk l (𝓝 T)) :
    Tendsto (fun k => centredC S (τk k) (Xk k) (Tk k)) l (𝓝 (centredC S τ X T)) := by
  unfold centredC transformS
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hS : Tendsto (fun k => (1 + cplx S * (Tk k - 1))ᵀ) l (𝓝 ((1 + cplx S * (T - 1))ᵀ)) :=
    (continuous_id.matrix_transpose.tendsto _).comp (tendsto_const_nhds.add (tendsto_const_nhds.mul (hT.sub_const 1)))
  exact (hS.mul (tendsto_const_nhds.sub (hτc.smul (hX.mul_const _)))).mul hT

omit [DecidableEq σ] in
/-- The sum `a + b + ‖Y‖_Φ` is lower semicontinuous in `(a, b, Φ, Y)`. -/
lemma lowerSemicontinuous_distSum :
    LowerSemicontinuous fun p : ℝ × ℝ × (Matrix σ σ ℂ × Matrix σ σ ℂ) =>
      ENNReal.ofReal p.1 + ENNReal.ofReal p.2.1 + relNorm p.2.2.1 p.2.2.2 := by
  have h1 : LowerSemicontinuous fun p : ℝ × ℝ × (Matrix σ σ ℂ × Matrix σ σ ℂ) =>
      ENNReal.ofReal p.1 + ENNReal.ofReal p.2.1 :=
    ((ENNReal.continuous_ofReal.comp continuous_fst).add
      (ENNReal.continuous_ofReal.comp (continuous_fst.comp continuous_snd))).lowerSemicontinuous
  have h2 : LowerSemicontinuous fun p : ℝ × ℝ × (Matrix σ σ ℂ × Matrix σ σ ℂ) => relNorm p.2.2.1 p.2.2.2 :=
    lowerSemicontinuous_relNorm.comp (continuous_snd.comp continuous_snd)
  exact h1.add h2

/-- **The opposite-sign distance passes to limits** along convergent times, trace gaps, two-resolvent matrices and
references, where `Δ + τ v_* ≠ 0` at the limit. -/
theorem distOpp_le_of_tendsto {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (𝒬 : Matrix σ σ ℂ) {Δ vS : ℂ} {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ)) (hτ0 : 0 ≤ τ)
    (hden : Δ + τ * vS ≠ 0) {vk : ℕ → σ → ℂ} {v : σ → ℂ} (hv : Tendsto vk atTop (𝓝 v))
    {Xk Kk : ℕ → Matrix σ σ ℂ} {X K : Matrix σ σ ℂ} (hX : Tendsto Xk atTop (𝓝 X)) (hK : Tendsto Kk atTop (𝓝 K))
    {ε : ℝ≥0∞} (h : ∀ k, distOpp S 𝒬 (τk k) Δ vS (vk k) (Xk k) (fun _ => vS) (Kk k) ≤ ε) :
    distOpp S 𝒬 τ Δ vS v X (fun _ => vS) K ≤ ε := by
  have hpos : 0 < ‖Δ‖ + τ := by
    rcases (norm_nonneg Δ).lt_or_eq with h1 | h1
    · linarith
    · rcases hτ0.lt_or_eq with h2 | h2
      · linarith
      · exfalso
        apply hden
        rw [← h2, norm_eq_zero.1 h1.symm]
        simp
  have hT := tendsto_transformT 𝒬 hτ hden hv
  have hT' := tendsto_transformT 𝒬 hτ hden (vk := fun _ => fun _ => vS) tendsto_const_nhds
  have hY := (tendsto_centredC S hτ hX hT).sub (tendsto_centredC S hτ hK hT')
  have hΦ := tendsto_energyForm hSB hB (a := ‖Δ‖) hτ hpos
  have hu : Tendsto (fun k => matOpNorm (Matrix.diagonal (fun x => vk k x - vS) * 𝒬)) atTop
      (𝓝 (matOpNorm (Matrix.diagonal (fun x => v x - vS) * 𝒬))) := by
    refine (continuous_matOpNorm.tendsto _).comp (Tendsto.mul_const _ ?_)
    exact (((continuous_id.sub continuous_const).matrix_diagonal.tendsto v).comp hv :)
  have hw : Tendsto (fun k => (τk k + ‖Δ‖) * matOpNorm (Xk k - Kk k)) atTop
      (𝓝 ((τ + ‖Δ‖) * matOpNorm (X - K))) :=
    (hτ.add_const _).mul ((continuous_matOpNorm.tendsto _).comp (hX.sub hK))
  exact le_of_tendsto_of_lsc lowerSemicontinuous_distSum (hu.prodMk_nhds (hw.prodMk_nhds (hΦ.prodMk_nhds hY)))
    (Eventually.of_forall h)

end DistOpp

end QD.Lib.DistOppLimit
