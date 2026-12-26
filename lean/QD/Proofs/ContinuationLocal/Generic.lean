module

public import QD.Proofs.ContinuationLocal.Drift

/-!
# Lemma 11.3, Step 1: the cancellations for any map of the state with zero sums along the curves

proof of Lemma 11.3: if a map of the state `(v, 𝒴)` has zero sums at every state of two branches (shift
`τS - uS_r`, continuation `(s' - s)S - uS_r`, Hermitian input), then its noise coefficients and its root drifts have zero sums,
by the first-order cancellation along `H + tV_ι` and the second-order cancellation along `H + tV_ι` and in `u`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexConjugate
open QD.Lib.TraceCalculus QD.Lib.ContinuationMap

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The map `Φ` of the state has zero sums at every state in `W` of two branches with a symmetric root variation. -/
def AlongGood (M : ℕ) (S : Matrix Λ Λ ℝ) (s s' : ℝ) (z₁ z₂ : ℂ) (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ))
    (W : Set ((Λ → ℂ) × (Λ → Λ → ℂ))) : Prop :=
  ∀ P : Matrix Λ Λ ℝ, P.IsSymm → ∀ (φ₁ φ₂ : State Λ M → Λ → ℂ) (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ)
    (x : State Λ M), (Matrix.of x.2).IsHermitian → (x, φ₁ x) ∈ shiftGood (S - s • S) P z₁ →
    (x, φ₂ x) ∈ shiftGood (S - s • S) P z₂ → ShiftFormulas (S - s • S) P z₁ φ₁ Ψ₁ x →
    ShiftFormulas (S - s • S) P z₂ φ₂ Ψ₂ x →
    IsUnit (1 - siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) * cplx ((s' - s) • S - x.1 • P)) →
    pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ x ∈ W → HasZeroSums (Matrix.of (Φ (pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ x)))

/-- The state of two branches at the base point is the continued pair. -/
lemma pairState_base (S P : Matrix Λ Λ ℝ) (s s' : ℝ) (z₁ z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g₁ g₂ : Λ → ℂ) {φ₁ φ₂ : State Λ M → Λ → ℂ} {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
    (h0₁ : φ₁ (baseState H) = g₁) (h0₂ : φ₂ (baseState H) = g₂)
    (hF₁ : ShiftFormulas (S - s • S) P z₁ φ₁ Ψ₁ (baseState H)) (hF₂ : ShiftFormulas (S - s • S) P z₂ φ₂ Ψ₂ (baseState H)) :
    pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H) =
      M7.contPoint S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ ∧
    pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H)) =
      Matrix.of.symm (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ) := by
  obtain ⟨e₁, t₁, -⟩ := formulas_base hF₁ h0₁
  obtain ⟨e₂, t₂, -⟩ := formulas_base hF₂ h0₂
  have e₁' : Ψ₁ (baseState H) = Matrix.of.symm (shiftedResolvent H S s z₁ g₁) := e₁
  have e₂' : Ψ₂ (baseState H) = Matrix.of.symm (shiftedResolvent H S s z₂ g₂) := e₂
  have hpc : pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H)) =
      Matrix.of.symm (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ) := by
    rw [pairConjL_apply, e₁', e₂']
    rfl
  have hst : siteTraces (shiftedResolvent H S s z₂ g₂)ᴴ = star g₂ := by
    rw [QD.Lib.siteTraces_conjTranspose, ← t₂]
  refine ⟨?_, hpc⟩
  simp only [pairState, h0₁, h0₂, hpc, M7.contPoint, hst]
  exact Prod.ext (congrArg (fun a => traceGap a (star g₂)) t₁) rfl

/-- Along the line `H + tV_ι` of two branches the map has zero sums, and the state stays in the domain of the
continuation. -/
theorem line_zero {S P : Matrix Λ Λ ℝ} (hP : P.IsSymm) {s s' : ℝ} {z₁ z₂ : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : H.IsHermitian) {g₁ g₂ : Λ → ℂ} {U₁ U₂ : Set (State Λ M)} {φ₁ φ₂ : State Λ M → Λ → ℂ}
    {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : baseState H ∈ U₁)
    (hx₂ : baseState H ∈ U₂) (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ U₁)
    (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ U₂) (h0₁ : φ₁ (baseState H) = g₁) (h0₂ : φ₂ (baseState H) = g₂)
    (hsol₁ : ∀ x ∈ U₁, (x, φ₁ x) ∈ shiftGood (S - s • S) P z₁) (hsol₂ : ∀ x ∈ U₂, (x, φ₂ x) ∈ shiftGood (S - s • S) P z₂)
    (hF₁ : ∀ x ∈ U₁, ShiftFormulas (S - s • S) P z₁ φ₁ Ψ₁ x) (hF₂ : ∀ x ∈ U₂, ShiftFormulas (S - s • S) P z₂ φ₂ Ψ₂ x)
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ *
      cplx S)))
    {Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ)} {W : Set ((Λ → ℂ) × (Λ → Λ → ℂ))} (hWo : IsOpen W)
    (hpW : M7.contPoint S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ ∈ W)
    (hgood : AlongGood M S s s' z₁ z₂ Φ W) (ι : CubeDirection Λ M) :
    let x₀ := baseState H
    let w : State Λ M := (0, Matrix.of.symm (direction S ι))
    (∀ᶠ t : ℝ in 𝓝 0, x₀ + t • w ∈ U₁ ∧ x₀ + t • w ∈ U₂ ∧
      (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w))) ∈ contSet S s') ∧
    ∀ᶠ t : ℝ in 𝓝 0, HasZeroSums (Matrix.of (Φ (pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • w)))) := by
  intro x₀ w
  have hx₀ : x₀ = baseState H := rfl
  have hw : w = (0, Matrix.of.symm (direction S ι)) := rfl
  have h0 : x₀ + (0 : ℝ) • w = x₀ := by rw [zero_smul, add_zero]
  obtain ⟨hp0', hpc'⟩ := pairState_base S P s s' z₁ z₂ H g₁ g₂ h0₁ h0₂ (hF₁ _ hx₁) (hF₂ _ hx₂)
  have hp0 : pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ =
      M7.contPoint S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ := hp0'
  have hpc : pairConjL (Ψ₁ x₀) (Ψ₂ x₀) =
      Matrix.of.symm (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ) := hpc'
  obtain ⟨-, hγ⟩ := hasDerivAt_pairState S s s' z₁ z₂ H g₁ g₂ P hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂ h0₁ h0₂
    (hF₁ _ hx₁) (hF₂ _ hx₂) hX ι
  have hmem0 : (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) ∈ contSet S s' := by
    simp only [contSet, Set.mem_ofPred_eq, hpc]
    exact hX
  have hcont : ContinuousAt (fun t : ℝ => (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w)))) 0 := by
    have q₁ := ((hΨ₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_line x₀ w 0) h0.symm
    have q₂ := ((hΨ₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_line x₀ w 0) h0.symm
    exact ((hasDerivAt_const (0 : ℝ) s).prodMk
      (ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => q₁) (fun _ => q₂))).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • w ∈ U₁ ∧ x₀ + t • w ∈ U₂ ∧
      (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w))) ∈ contSet S s' :=
    (eventually_line_mem hU₁ hx₁ w).and ((eventually_line_mem hU₂ hx₂ w).and
      (hcont.preimage_mem_nhds (by
        simp only [h0]
        exact (isOpen_contSet S s').mem_nhds hmem0)))
  have hWev : ∀ᶠ t : ℝ in 𝓝 0, pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • w) ∈ W :=
    hγ.continuousAt.eventually_mem (by
      change W ∈ 𝓝 (pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + (0 : ℝ) • w))
      rw [h0, hp0]
      exact hWo.mem_nhds hpW)
  refine ⟨hev, (hev.and hWev).mono fun t ⟨⟨ht₁, ht₂, htC⟩, htW⟩ => ?_⟩
  have hx0 : (x₀ + t • w).1 = 0 := by
    simp only [hx₀, hw, baseState, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  have hHt : (Matrix.of (x₀ + t • w).2).IsHermitian := by
    change (H + t • direction S ι).IsHermitian
    exact isHermitian_add_smul hH (QD.Lib.Direction.isHermitian_direction S ι) t
  rw [← pairStateU_eq S P s s' φ₁ φ₂ Ψ₁ Ψ₂ _ hx0] at htW ⊢
  refine hgood P hP φ₁ φ₂ Ψ₁ Ψ₂ _ hHt (hsol₁ _ ht₁) (hsol₂ _ ht₂) (hF₁ _ ht₁) (hF₂ _ ht₂) ?_ htW
  rw [hx0, zero_smul, sub_zero, QD.Lib.Cplx.cplx_smul, Matrix.mul_smul]
  exact htC

/-- Along the root variation `u` of two branches the map has zero sums. -/
theorem u_zero {S P : Matrix Λ Λ ℝ} (hP : P.IsSymm) {s s' : ℝ} {z₁ z₂ : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : H.IsHermitian) {g₁ g₂ : Λ → ℂ} {U₁ U₂ : Set (State Λ M)} {φ₁ φ₂ : State Λ M → Λ → ℂ}
    {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : baseState H ∈ U₁)
    (hx₂ : baseState H ∈ U₂) (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ U₁)
    (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ U₂) (h0₁ : φ₁ (baseState H) = g₁) (h0₂ : φ₂ (baseState H) = g₂)
    (hsol₁ : ∀ x ∈ U₁, (x, φ₁ x) ∈ shiftGood (S - s • S) P z₁) (hsol₂ : ∀ x ∈ U₂, (x, φ₂ x) ∈ shiftGood (S - s • S) P z₂)
    (hF₁ : ∀ x ∈ U₁, ShiftFormulas (S - s • S) P z₁ φ₁ Ψ₁ x) (hF₂ : ∀ x ∈ U₂, ShiftFormulas (S - s • S) P z₂ φ₂ Ψ₂ x)
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Matrix.of (pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H))) * cplx S)))
    {Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ)} {W : Set ((Λ → ℂ) × (Λ → Λ → ℂ))} (hWo : IsOpen W)
    (hpW : M7.contPoint S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ ∈ W)
    (hgood : AlongGood M S s s' z₁ z₂ Φ W) :
    let wu : State Λ M := (1, 0)
    ∀ᶠ u : ℝ in 𝓝 0, HasZeroSums (Matrix.of (Φ (pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + u • wu)))) := by
  intro wu
  set x₀ := baseState H with hx₀
  have h0 : x₀ + (0 : ℝ) • wu = x₀ := by rw [zero_smul, add_zero]
  have ht : ∀ t : ℝ, (x₀ + t • wu).1 = t := fun t => by
    simp only [hx₀, baseState, wu, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, zero_add]
  have hl := hasDerivAt_line x₀ wu 0
  have q₁ := ((hΨ₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hl h0.symm
  have q₂ := ((hΨ₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hl h0.symm
  have hXc : ContinuousAt (fun t : ℝ => siteOfL (pairConjL (Ψ₁ (x₀ + t • wu)) (Ψ₂ (x₀ + t • wu)))) 0 :=
    siteOfL.continuous.continuousAt.comp
      (ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => q₁) (fun _ => q₂)).continuousAt
  have hCc : ContinuousAt (fun t : ℝ => cplx ((s' - s) • S - (x₀ + t • wu).1 • P)) 0 := by
    have e : (fun t : ℝ => cplx ((s' - s) • S - (x₀ + t • wu).1 • P)) =
        fun t : ℝ => cplx ((s' - s) • S) - t • cplx P := funext fun t => by
      rw [ht, QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul t (A := P), Complex.coe_smul]
    rw [e]
    exact (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
  have hdet : ContinuousAt (fun t : ℝ => (1 - siteOfL (pairConjL (Ψ₁ (x₀ + t • wu)) (Ψ₂ (x₀ + t • wu))) *
      cplx ((s' - s) • S - (x₀ + t • wu).1 • P)).det) 0 :=
    (continuous_id.matrix_det).continuousAt.comp (continuousAt_const.sub (hXc.mul hCc))
  have hA0 : (1 - siteOfL (pairConjL (Ψ₁ (x₀ + (0 : ℝ) • wu)) (Ψ₂ (x₀ + (0 : ℝ) • wu))) *
      cplx ((s' - s) • S - (x₀ + (0 : ℝ) • wu).1 • P)).det ≠ 0 := by
    rw [h0, show x₀.1 = 0 from rfl, zero_smul, sub_zero, QD.Lib.Cplx.cplx_smul, Matrix.mul_smul]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hX).ne_zero
  have hev := (hdet.eventually_ne hA0).and ((eventually_line_mem hU₁ hx₁ wu).and (eventually_line_mem hU₂ hx₂ wu))
  have hγ := hasDerivAt_pairStateU S P s s' hU₁ hU₂ hφ₁ hφ₂ hΨ₁ hΨ₂ x₀ rfl hx₁ hx₂ hX
  have hWev : ∀ᶠ t : ℝ in 𝓝 0, pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • wu) ∈ W :=
    hγ.continuousAt.eventually_mem (by
      change W ∈ 𝓝 (pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + (0 : ℝ) • wu))
      rw [h0, pairStateU_eq S P s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ rfl,
        (pairState_base S P s s' z₁ z₂ H g₁ g₂ h0₁ h0₂ (hF₁ _ hx₁) (hF₂ _ hx₂)).1]
      exact hWo.mem_nhds hpW)
  refine (hev.and hWev).mono fun t ⟨⟨hd, ht₁, ht₂⟩, htW⟩ => ?_
  have hHt : (Matrix.of (x₀ + t • wu).2).IsHermitian := by
    have e : (x₀ + t • wu).2 = x₀.2 := by
      simp only [wu, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    rw [e]
    exact hH
  exact hgood P hP φ₁ φ₂ Ψ₁ Ψ₂ _ hHt (hsol₁ _ ht₁) (hsol₂ _ ht₂) (hF₁ _ ht₁) (hF₂ _ ht₂)
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)) htW

/-- **Step 1**: the noise coefficients and the root drifts of a map of the state with zero sums along the curves have zero
row and column sums. -/
theorem zeroSums_generic (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s s' : ℝ)
    (z₁ z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (g₁ g₂ : Λ → ℂ)
    (hA₁ : IsUnit (shiftedArg H S s z₁ g₁)) (hg₁ : ∀ x, g₁ x = siteTrace (shiftedResolvent H S s z₁ g₁) x)
    (hJ₁ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₁ g₁) *
      cplx S)))
    (hA₂ : IsUnit (shiftedArg H S s z₂ g₂)) (hg₂ : ∀ x, g₂ x = siteTrace (shiftedResolvent H S s z₂ g₂) x)
    (hJ₂ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₂ g₂) (shiftedResolvent H S s z₂ g₂) *
      cplx S)))
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ *
      cplx S)))
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ)) (W : Set ((Λ → ℂ) × (Λ → Λ → ℂ))) (hWo : IsOpen W)
    (hpW : M7.contPoint S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ ∈ W)
    (hΦ : ContDiffOn ℝ 2 Φ W) (hgood : AlongGood M S s s' z₁ z₂ Φ W) :
    let G₁ := shiftedResolvent H S s z₁ g₁
    let G₂ := (shiftedResolvent H S s z₂ g₂)ᴴ
    let ZS : Matrix Λ Λ ℂ → Prop := fun K => (∀ x, ∑ y, K x y = 0) ∧ ∀ y, ∑ x, K x y = 0
    (∀ ι : CubeDirection Λ M,
      ZS (Matrix.of (M7.itoNoise Φ (M7.contPoint S s s' G₁ G₂) (M7.contPointNoise S s s' G₁ G₂ ι)))) ∧
    ∀ r : Root Λ, ZS (Matrix.of (M7.itoRootDrift Φ (M7.contPoint S s s' G₁ G₂) (M7.contPointRootDrift S s s' G₁ G₂ r)
      (M7.directionSet r) (M7.contPointNoise S s s' G₁ G₂))) := by
  intro G₁ G₂ ZS
  have hconv : ∀ v : Λ → Λ → ℂ, (∀ L : (Λ → Λ → ℂ) →L[ℝ] ℂ, (∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z →
      L (Matrix.of.symm Z) = 0) → L v = 0) → ZS (Matrix.of v) := fun v h =>
    ⟨fun x => h (rowSumL x) fun Z hZ => rowSumL_eq_zero hZ x, fun y => h (colSumL y) fun Z hZ => colSumL_eq_zero hZ y⟩
  have hΦp : ContDiffAt ℝ 2 Φ (M7.contPoint S s s' G₁ G₂) := hΦ.contDiffAt (hWo.mem_nhds hpW)
  set x₀ := baseState H with hx₀
  refine ⟨fun ι => hconv _ fun L hL => ?_, fun r => hconv _ fun L hL => ?_⟩
  · obtain ⟨U₁, φ₁, Ψ₁, hU₁, hx₁, hφ₁, hΨ₁, h0₁, hsol₁, hF₁⟩ := exists_branch S 0 s z₁ H g₁ hA₁ hg₁ hJ₁
    obtain ⟨U₂, φ₂, Ψ₂, hU₂, hx₂, hφ₂, hΨ₂, h0₂, hsol₂, hF₂⟩ := exists_branch S 0 s z₂ H g₂ hA₂ hg₂ hJ₂
    obtain ⟨hp0, hγ⟩ := hasDerivAt_pairState S s s' z₁ z₂ H g₁ g₂ 0 hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂ h0₁ h0₂
      (hF₁ _ hx₁) (hF₂ _ hx₂) hX ι
    obtain ⟨-, hZ⟩ := line_zero Matrix.isSymm_zero hH hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂ h0₁ h0₂ hsol₁ hsol₂ hF₁ hF₂ hX hWo
      hpW hgood ι
    have h0 : x₀ + (0 : ℝ) • ((0, Matrix.of.symm (direction S ι)) : State Λ M) = x₀ := by rw [zero_smul, add_zero]
    have e : (fun t : ℝ => pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • ((0, Matrix.of.symm (direction S ι)) : State Λ M))) 0 =
        M7.contPoint S s s' G₁ G₂ := by
      change pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + (0 : ℝ) • ((0, Matrix.of.symm (direction S ι)) : State Λ M)) = _
      rw [h0]
      exact hp0
    have hd : DifferentiableAt ℝ Φ ((fun t : ℝ => pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂
        (x₀ + t • ((0, Matrix.of.symm (direction S ι)) : State Λ M))) 0) := by
      rw [e]
      exact hΦp.differentiableAt two_ne_zero
    have h := clm_fderiv_eq_zero _ L hγ hd (hZ.mono fun t ht => hL _ ht)
    have e' : pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + (0 : ℝ) • ((0, Matrix.of.symm (direction S ι)) : State Λ M)) =
        M7.contPoint S s s' G₁ G₂ := e
    rw [e'] at h
    exact h
  · have hP : (rootMatrix S r).IsSymm := Matrix.IsSymm.ext fun i j => QD.Lib.Direction.rootMatrix_symm S hsymm r j i
    obtain ⟨U₁, φ₁, Ψ₁, hU₁, hx₁, hφ₁, hΨ₁, h0₁, hsol₁, hF₁⟩ := exists_branch S (rootMatrix S r) s z₁ H g₁ hA₁ hg₁ hJ₁
    obtain ⟨U₂, φ₂, Ψ₂, hU₂, hx₂, hφ₂, hΨ₂, h0₂, hsol₂, hF₂⟩ := exists_branch S (rootMatrix S r) s z₂ H g₂ hA₂ hg₂ hJ₂
    obtain ⟨hbase, hpc⟩ := pairState_base S (rootMatrix S r) s s' z₁ z₂ H g₁ g₂ h0₁ h0₂ (hF₁ _ hx₁) (hF₂ _ hx₂)
    refine itoRootDrift_zero Φ L _ _ _ _ _
      (fun ι => pairAcc S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ (0, Matrix.of.symm (direction S ι))) ?_ ?_
      (contPointRootDrift_eq S hS hsymm s s' z₁ z₂ H g₁ g₂ r (hF₁ _ hx₁) h0₁ (hF₂ _ hx₂) h0₂ hX)
    · intro ι _
      obtain ⟨hev, hZ⟩ := line_zero hP hH hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂ h0₁ h0₂ hsol₁ hsol₂ hF₁ hF₂ hX hWo hpW hgood ι
      obtain ⟨hp0, hγ⟩ := hasDerivAt_pairState S s s' z₁ z₂ H g₁ g₂ (rootMatrix S r) hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂
        h0₁ h0₂ (hF₁ _ hx₁) (hF₂ _ hx₂) hX ι
      obtain ⟨hvel, hacc⟩ := second_pairState S s s' hU₁ hU₂ hφ₁ hφ₂ hΨ₁ hΨ₂ x₀ (0, Matrix.of.symm (direction S ι))
        hx₁ hx₂ hev
      have hq := hvel.self_of_nhds.unique hγ
      have h0 : x₀ + (0 : ℝ) • ((0, Matrix.of.symm (direction S ι)) : State Λ M) = x₀ := by rw [zero_smul, add_zero]
      exact clm_second_eq_zero Φ L (by simp only [h0]; exact hp0) hq hvel hacc hΦp
        (hZ.mono fun t ht => hL _ ht)
    · have hXu : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Matrix.of (pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) * cplx S)) := by
        rw [hpc]
        exact hX
      have hu := u_zero hP hH hU₁ hU₂ hx₁ hx₂ hφ₁ hφ₂ hΨ₁ hΨ₂ h0₁ h0₂ hsol₁ hsol₂ hF₁ hF₂ hXu hWo hpW hgood
      have hγu := hasDerivAt_pairStateU S (rootMatrix S r) s s' hU₁ hU₂ hφ₁ hφ₂ hΨ₁ hΨ₂ x₀ rfl hx₁ hx₂ hXu
      have h0 : x₀ + (0 : ℝ) • ((1, 0) : State Λ M) = x₀ := by rw [zero_smul, add_zero]
      have e : (fun t : ℝ => pairStateU S (rootMatrix S r) s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • ((1, 0) : State Λ M))) 0 =
          M7.contPoint S s s' G₁ G₂ := by
        change pairStateU S (rootMatrix S r) s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + (0 : ℝ) • ((1, 0) : State Λ M)) = _
        rw [h0, pairStateU_eq _ _ _ _ _ _ _ _ x₀ rfl]
        exact hbase
      have hd : DifferentiableAt ℝ Φ ((fun t : ℝ => pairStateU S (rootMatrix S r) s s' φ₁ φ₂ Ψ₁ Ψ₂
          (x₀ + t • ((1, 0) : State Λ M))) 0) := by
        rw [e]
        exact hΦp.differentiableAt two_ne_zero
      have h := clm_fderiv_eq_zero Φ L hγu hd (hu.mono fun t ht => hL _ ht)
      have e' : pairStateU S (rootMatrix S r) s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + (0 : ℝ) • ((1, 0) : State Λ M)) =
          M7.contPoint S s s' G₁ G₂ := e
      rw [e'] at h
      exact h

end QD.ContinuationLocal
