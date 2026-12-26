module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Fibre
public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Calculus
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Rank form ⇒ standard form: the map `W`

Index set `ℕ`, a measurable density matrix `ρ`. At almost every `s ∈ I` every finite block of `ρ(s)` is positive semidefinite
and of unbounded rank; the fibre vectors `x n s = fib (ρ · · s) n ∈ ℓ²` have Gram matrix `ρ(s)`, so `X n = [x n] ∈ L²(I; ℓ²)`
has `⟪X m, X n⟫ = ⟪b m, 1_I(A) b n⟫`. `W` is the continuous extension of `Σ c_n b_n ↦ Σ c_n X n` (`LinearMap.extendOfNorm`),
and `‖W v‖ = ‖1_I(A) v‖`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace UnboundedSpectral.MultiplicityEquivalence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The hypotheses of the construction (index set `ℕ`, measurable densities, unbounded rank a.e.). -/
structure CoreHyp (A : E →ₗ.[ℂ] E) (Φ : (ℝ → ℂ) → E →L[ℂ] E) (b : ℕ → E) (I : Set ℝ) (ρ : ℕ → ℕ → ℝ → ℂ) :
    Prop where
  hΦ : IsBorelCalculus A Φ
  hAlg : BorelCalculusAlgebra.Stmt
  hMeas : BorelCalculusMeasures.Stmt
  hb : Dense (Submodule.span ℂ (Set.range b) : Set E)
  hI : MeasurableSet I
  hρ : IsSpectralDensityOn Φ b I ρ
  hρm : ∀ i j, Measurable (ρ i j)
  hrank : ∀ᵐ s ∂(volume.restrict I), ∀ k : ℕ, ∃ F : Finset ℕ, k ≤ (Matrix.of fun i j : F => ρ i j s).rank

/-- `L²(I; ℓ²(ℕ))`. -/
noncomputable abbrev L2I (I : Set ℝ) := Lp L2N 2 (volume.restrict I)

namespace CoreHyp

variable {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} {b : ℕ → E} {I : Set ℝ} {ρ : ℕ → ℕ → ℝ → ℂ}
  (H : CoreHyp A Φ b I ρ)
include H

theorem hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1)) := (H.hMeas E A Φ H.hΦ).2.1

theorem hcalc : ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → IsSpectralMeasureOfCalculus Φ ψ μ :=
  fun ψ μ hμ => ((H.hMeas E A Φ H.hΦ).2.2.1 ψ μ).2 hμ

/-- The good points: positive semidefinite blocks and unbounded rank. -/
theorem ae_good : ∀ᵐ s ∂(volume.restrict I), (∀ N, (Matrix.of fun i j : Fin N => ρ i j s).PosSemidef) ∧
    ∀ k : ℕ, ∃ F : Finset ℕ, k ≤ (Matrix.of fun i j : F => ρ i j s).rank := by
  filter_upwards [ae_posSemidef H.hI H.hP H.hρ, H.hrank] with s h1 h2
  exact ⟨h1, h2⟩

theorem norm_proj_le (v : E) : ‖Φ (I.indicator 1) v‖ ≤ ‖v‖ := by
  have h1 : ∀ s, ‖I.indicator (1 : ℝ → ℂ) s‖ ≤ 1 := fun s => by
    by_cases hs : s ∈ I <;> simp [hs]
  have hm : Measurable (I.indicator (1 : ℝ → ℂ)) := measurable_const.indicator H.hI
  have hn := ((H.hAlg E A Φ H.hΦ).2 _ _ hm ⟨1, h1⟩ hm ⟨1, h1⟩).2.2.2.2 1 h1
  simpa using (Φ (I.indicator 1)).le_of_opNorm_le hn v

/-- The fibre vectors have Gram matrix `ρ`, a.e. on `I`. -/
theorem ae_inner_fib : ∀ᵐ s ∂(volume.restrict I), ∀ m n,
    ⟪fib (fun i j => ρ i j s) m, fib (fun i j => ρ i j s) n⟫_ℂ = ρ m n s := by
  filter_upwards [H.ae_good] with s hs m n
  exact inner_fib_eq hs.1 m n

theorem memLp_fib (n : ℕ) : MemLp (fun s => fib (fun i j => ρ i j s) n) 2 (volume.restrict I) := by
  refine (memLp_two_iff_integrable_sq_norm (stronglyMeasurable_fib H.hρm n).aestronglyMeasurable).2
    ((Complex.reCLM.integrable_comp (H.hρ n n).1).congr ?_)
  filter_upwards [H.ae_inner_fib] with s hs
  rw [Complex.reCLM_apply, ← hs n n, @norm_sq_eq_re_inner ℂ]
  rfl

/-- The class of the fibre vector `x n` in `L²(I; ℓ²)`. -/
noncomputable def X (n : ℕ) : L2I I := (H.memLp_fib n).toLp _

theorem coeFn_X (n : ℕ) : (H.X n : ℝ → L2N) =ᵐ[volume.restrict I] fun s => fib (fun i j => ρ i j s) n :=
  MemLp.coeFn_toLp _

theorem inner_X (m n : ℕ) : ⟪H.X m, H.X n⟫_ℂ = ⟪b m, Φ (I.indicator 1) (b n)⟫_ℂ := by
  rw [L2.inner_def, (H.hρ m n).2 I subset_rfl H.hI]
  refine integral_congr_ae ?_
  filter_upwards [H.coeFn_X m, H.coeFn_X n, H.ae_inner_fib] with s h1 h2 h3
  rw [h1, h2, h3]

/-- `Σ c_n X n`. -/
noncomputable def T₂ : (ℕ →₀ ℂ) →ₗ[ℂ] L2I I := Finsupp.linearCombination ℂ H.X

theorem inner_T (c d : ℕ →₀ ℂ) :
    ⟪H.T₂ c, H.T₂ d⟫_ℂ = ⟪Finsupp.linearCombination ℂ b c, Φ (I.indicator 1) (Finsupp.linearCombination ℂ b d)⟫_ℂ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, inner_add_left, inner_add_left, h₁, h₂]
  | single i a =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, map_add, inner_add_right, inner_add_right, h₁, h₂]
    | single j a' =>
      simp only [T₂, Finsupp.linearCombination_single, map_smul, inner_smul_left, inner_smul_right, H.inner_X]

theorem norm_T (c : ℕ →₀ ℂ) : ‖H.T₂ c‖ = ‖Φ (I.indicator 1) (Finsupp.linearCombination ℂ b c)‖ := by
  have h := H.inner_T c c
  rw [inner_starProjection (H.hP I H.hI), inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖H.T₂ c‖ ^ 2 = ‖Φ (I.indicator 1) (Finsupp.linearCombination ℂ b c)‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem denseRange_T₁ : DenseRange (Finsupp.linearCombination ℂ b) := by
  have h : Set.range (Finsupp.linearCombination ℂ b) = (Submodule.span ℂ (Set.range b) : Set E) := by
    rw [← Finsupp.range_linearCombination, LinearMap.coe_range]
  rw [DenseRange, h]
  exact H.hb

theorem bound_T : ∃ C, ∀ c, ‖H.T₂ c‖ ≤ C * ‖Finsupp.linearCombination ℂ b c‖ :=
  ⟨1, fun c => by rw [one_mul, H.norm_T]; exact H.norm_proj_le _⟩

/-- **The map `W : E → L²(I; ℓ²)`.** -/
noncomputable def W : E →L[ℂ] L2I I := H.T₂.extendOfNorm (Finsupp.linearCombination ℂ b)

theorem W_T (c : ℕ →₀ ℂ) : H.W (Finsupp.linearCombination ℂ b c) = H.T₂ c :=
  LinearMap.extendOfNorm_eq H.denseRange_T₁ H.bound_T c

theorem W_b (n : ℕ) : H.W (b n) = H.X n := by
  have h := H.W_T (Finsupp.single n 1)
  rwa [Finsupp.linearCombination_single, one_smul, T₂, Finsupp.linearCombination_single, one_smul] at h

/-- **`W` is a partial isometry with initial space `Ran 1_I(A)`.** -/
theorem norm_W (v : E) : ‖H.W v‖ = ‖Φ (I.indicator 1) v‖ := by
  refine H.denseRange_T₁.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
  rw [H.W_T, H.norm_T]

theorem inner_W (u v : E) : ⟪H.W u, H.W v⟫_ℂ = ⟪u, Φ (I.indicator 1) v⟫_ℂ :=
  inner_map_eq_inner_proj (H.hP I H.hI) H.norm_W u v

end CoreHyp

/-- Unbounded block ranks force infinitely many nonzero pivots. -/
theorem pivots_infinite {a : ℕ → ℕ → ℂ} (ha : ∀ N, (Matrix.of fun i j : Fin N => a i j).PosSemidef)
    (hr : ∀ k : ℕ, ∃ F : Finset ℕ, k ≤ (Matrix.of fun i j : F => a i j).rank) : {m | chol a m m ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨F, hF⟩ := hr (N + 2)
  have hle := rank_le_of_pivot ha (N := N + 1) (fun m hm => by
    by_contra h
    exact absurd (hN h) (by omega)) F
  omega

end UnboundedSpectral.MultiplicityEquivalence
