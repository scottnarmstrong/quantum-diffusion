module

public import QD.Statements.M1.ResidualClaim
public import QD.Proofs.M2Cancellation.Flow
public import QD.Proofs.M2Cancellation.Generator

/-!
# Identities on Ward pairs and their derivatives at each root

proof of Lemma 6.3: a matrix function of `(v, 𝒴)` whose row and column sums vanish on Ward pairs has
vanishing sums after differentiating in a noise direction, in an input direction, and after applying the generator
`∂_r + ½∑_{ι∈b}∂²_{V_ι}` of the root `b`.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.M2Cancellation

open QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The row and column sums of a matrix given by its entries. -/
noncomputable def zsL : (Λ → Λ → ℂ) →L[ℝ] (Λ → ℂ) × (Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (Matrix.of A *ᵥ fun _ => 1, (fun _ => 1) ᵥ* Matrix.of A)
      map_add' := fun A B => by
        have e : Matrix.of (A + B) = Matrix.of A + Matrix.of B := rfl
        rw [e, Matrix.add_mulVec, Matrix.vecMul_add]
        rfl
      map_smul' := fun c A => by
        have e : Matrix.of (c • A) = c • Matrix.of A := rfl
        rw [e, Matrix.smul_mulVec, Matrix.vecMul_smul]
        rfl }

lemma zsL_eq_zero (A : Λ → Λ → ℂ) : zsL A = 0 ↔ HasZeroSums (Matrix.of A) :=
  Prod.ext_iff

/-- The conclusion for one matrix function `Φ` of `(v, 𝒴)`: zero sums for `Φ`, its noise coefficients `q`, the drifts `d` of
the roots and the input derivatives `e`. -/
@[expose] def GoodAt (p₀ : (Λ → ℂ) × (Λ → Λ → ℂ)) (q : CubeDirection Λ M → (Λ → ℂ) × (Λ → Λ → ℂ))
    (d : Root Λ → (Λ → ℂ) × (Λ → Λ → ℂ))
    (e : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) × (Λ → Λ → ℂ))
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) : Prop :=
  HasZeroSums (Matrix.of (Φ p₀)) ∧ ContDiffAt ℝ 2 Φ p₀ ∧
    (∀ ι, HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (q ι)))) ∧
    (∀ r : Root Λ, HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (d r) +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, fderiv ℝ (fderiv ℝ Φ) p₀ (q ι) (q ι)))) ∧
    ∀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₁.IsHermitian → HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (e H₁)))

section Data

variable (S : Matrix Λ Λ ℝ) (t s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- The datum `(v, 𝒴)`. -/
@[expose] noncomputable def dataP (g₁ g₂ : Λ → ℂ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGap g₁ g₂, Matrix.of.symm (continuation S (s' - t) (twoRes G₁ G₂)))

/-- The noise coefficients of `(v, 𝒴)`. -/
@[expose] noncomputable def dataQ (ι : CubeDirection Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (traceCoeff S t G₁ (direction S ι) - traceCoeff S t G₂ (direction S ι)),
    Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) * pairNoise S t G₁ G₂ ι *
      contFactorRight S (s' - t) (twoRes G₁ G₂)))

/-- The drift of `(v, 𝒴)` at a root. -/
@[expose] noncomputable def dataD (r : Root Λ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (rootTraceDrift S t G₁ r - rootTraceDrift S t G₂ r),
    Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) * (pairRootDrift S t G₁ G₂ r + ((s' - t : ℝ) : ℂ) •
      ∑ ι : CubeDirection Λ M with ι.root = r, pairNoise S t G₁ G₂ ι * cplx S *
        contFactorLeft S (s' - t) (twoRes G₁ G₂) * pairNoise S t G₁ G₂ ι) *
      contFactorRight S (s' - t) (twoRes G₁ G₂)))

/-- The derivative of `(v, 𝒴)` under an input drift `H₁`. -/
@[expose] noncomputable def dataE (H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (inputTraceDrift S t G₁ H₁ - inputTraceDrift S t G₂ H₁),
    Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) *
      (twoRes (inputDrift S t G₁ H₁) G₂ + twoRes G₁ (inputDrift S t G₂ H₁)) *
      contFactorRight S (s' - t) (twoRes G₁ G₂)))

end Data

section Algebra

variable (S : Matrix Λ Λ ℝ) (t s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- The second derivative of a shifted resolvent in the direction `ι`, with `E` that of its trace field. -/
@[expose] noncomputable def secondRes (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E : Λ → ℂ) (ι : CubeDirection Λ M) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (2 : ℝ) • (G * modDirection S t G (direction S ι) * G * modDirection S t G (direction S ι) * G) +
    ((1 - t : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ E) * G)

/-- The second derivative of `X` in the direction `ι`. -/
@[expose] noncomputable def secondX (E₁ E₂ : Λ → ℂ) (ι : CubeDirection Λ M) : Matrix Λ Λ ℂ :=
  twoRes (secondRes S t G₁ E₁ ι) G₂ + twoRes (resolventNoise S t G₁ ι) (resolventNoise S t G₂ ι) +
    (twoRes (resolventNoise S t G₁ ι) (resolventNoise S t G₂ ι) + twoRes G₁ (secondRes S t G₂ E₂ ι))

/-- The second derivative of `(v, 𝒴)` in the direction `ι`. -/
@[expose] noncomputable def dataC (E₁ E₂ : Λ → ℂ) (ι : CubeDirection Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (E₁ - E₂),
    Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) * secondX S t G₁ G₂ E₁ E₂ ι *
        contFactorRight S (s' - t) (twoRes G₁ G₂) + (2 : ℝ) •
      (contFactorLeft S (s' - t) (twoRes G₁ G₂) * pairNoise S t G₁ G₂ ι * (((s' - t : ℝ) : ℂ) • cplx S) *
        contFactorLeft S (s' - t) (twoRes G₁ G₂) * pairNoise S t G₁ G₂ ι *
          contFactorRight S (s' - t) (twoRes G₁ G₂))))

/-- The derivative of the trace field in `r`, for `𝒮₀ = τS - rP`. -/
@[expose] noncomputable def traceR (P : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Λ → ℂ :=
  -(traceSolve S t G *ᵥ siteTraces (G * orbDiag (cplx P *ᵥ g) * G))

/-- The derivative of the shifted resolvent in `r`. -/
@[expose] noncomputable def resR (P : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  -(G * (orbDiag (cplx P *ᵥ g) - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceR S t P G g)) * G)

/-- The derivative of `(v, 𝒴)` in `r`. -/
@[expose] noncomputable def dataR (P : Matrix Λ Λ ℝ) (g₁ g₂ : Λ → ℂ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (traceR S t P G₁ g₁ - traceR S t P G₂ g₂),
    Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) *
        (twoRes (resR S t P G₁ g₁) G₂ + twoRes G₁ (resR S t P G₂ g₂)) *
          contFactorRight S (s' - t) (twoRes G₁ G₂) -
      continuation S (s' - t) (twoRes G₁ G₂) * cplx P * continuation S (s' - t) (twoRes G₁ G₂)))

/-- **The generator of a root** applied to `(v, 𝒴)` gives its drift (proof of Lemma 6.3). -/
lemma dataR_add_sum (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hXu : IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S))) (r : Root Λ) (g₁ g₂ : Λ → ℂ)
    (hg₁ : g₁ = siteTraces G₁) (hg₂ : g₂ = siteTraces G₂) (E₁ E₂ : CubeDirection Λ M → Λ → ℂ)
    (hE₁ : ∀ ι, E₁ ι = traceSolve S t G₁ *ᵥ ((2 : ℝ) • siteTraces
      (G₁ * modDirection S t G₁ (direction S ι) * G₁ * modDirection S t G₁ (direction S ι) * G₁)))
    (hE₂ : ∀ ι, E₂ ι = traceSolve S t G₂ *ᵥ ((2 : ℝ) • siteTraces
      (G₂ * modDirection S t G₂ (direction S ι) * G₂ * modDirection S t G₂ (direction S ι) * G₂))) :
    dataR S t s' G₁ G₂ (rootMatrix S r) g₁ g₂ +
        (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, dataC S t s' G₁ G₂ (E₁ ι) (E₂ ι) ι =
      dataD S t s' G₁ G₂ r := by
  have t1 : traceR S t (rootMatrix S r) G₁ g₁ +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, E₁ ι = rootTraceDrift S t G₁ r := by
    simp only [hE₁]
    rw [traceR, hg₁]
    exact traceDrift_generator S t r hS hsymm G₁
  have t2 : traceR S t (rootMatrix S r) G₂ g₂ +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, E₂ ι = rootTraceDrift S t G₂ r := by
    simp only [hE₂]
    rw [traceR, hg₂]
    exact traceDrift_generator S t r hS hsymm G₂
  have g1 : resR S t (rootMatrix S r) G₁ g₁ +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, secondRes S t G₁ (E₁ ι) ι = rootDrift S t G₁ r := by
    have h := resolventDrift_generator S t r hS hsymm G₁ _ E₁ t1
    rw [← hg₁] at h
    exact h
  have g2 : resR S t (rootMatrix S r) G₂ g₂ +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, secondRes S t G₂ (E₂ ι) ι = rootDrift S t G₂ r := by
    have h := resolventDrift_generator S t r hS hsymm G₂ _ E₂ t2
    rw [← hg₂] at h
    exact h
  have hX : twoRes (resR S t (rootMatrix S r) G₁ g₁) G₂ + twoRes G₁ (resR S t (rootMatrix S r) G₂ g₂) +
      (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, secondX S t G₁ G₂ (E₁ ι) (E₂ ι) ι =
      pairRootDrift S t G₁ G₂ r + twoRes G₁ G₂ * cplx (rootMatrix S r) * twoRes G₁ G₂ :=
    pairDrift_generator S t r hS hsymm G₁ G₂ _ _ _ _ g1 g2
  obtain ⟨-, hRX, hXR⟩ := contFactorRight_eq S (s' - t) (twoRes G₁ G₂) hXu
  have hY := contDrift_generator (Finset.univ.filter fun ι : CubeDirection Λ M => ι.root = r)
    _ _ _ _ (cplx (rootMatrix S r)) (cplx S) _ (pairRootDrift S t G₁ G₂ r) (s' - t)
    (fun ι => pairNoise S t G₁ G₂ ι) (fun ι => secondX S t G₁ G₂ (E₁ ι) (E₂ ι) ι) hRX hXR hX
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    simp only [dataR, dataC, dataD]
    rw [← t1, ← t2, ← Finset.smul_sum, smul_comm (1 / 2 : ℝ) ((2 * Complex.I)⁻¹), ← smul_add,
      Finset.sum_sub_distrib, smul_sub (1 / 2 : ℝ)]
    congr 1
    abel
  · rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    refine Eq.trans ?_ (congrArg toEntriesL hY)
    rw [map_add, map_smul, map_sum]
    rfl

end Algebra

/-- The Ward identities along the lines through the data, for branches with any perturbation `P`. -/
@[expose] def WardLines (S : Matrix Λ Λ ℝ) (t s' : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ)
    (g₁ g₂ : Λ → ℂ) : Prop :=
  ∀ (P : Matrix Λ Λ ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ) (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ)
    (U₁ U₂ : Set (State Λ M)), Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁ → Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂ → P.IsSymm →
    ∀ w : State Λ M, (∀ ε : ℝ, (Matrix.of (baseState H + ε • w).2).IsHermitian) →
    ∀ᶠ ε : ℝ in 𝓝 0, WardPair S (1 - s') (specGap z₁ z₂)
      (flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)).1
      (Matrix.of (flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)).2)

/-- Zero sums along a curve through the datum on which the Ward identities hold. -/
lemma curve_zero {S : Matrix Λ Λ ℝ} {τ' : ℝ} {Δ : ℂ} {Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ}
    {p₀ : (Λ → ℂ) × (Λ → Λ → ℂ)}
    (hz : ∀ᶠ p in 𝓝 p₀, WardPair S τ' Δ p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p)))
    (cv : ℝ → (Λ → ℂ) × (Λ → Λ → ℂ)) (hcont : ContinuousAt cv 0) (h0 : cv 0 = p₀)
    (hW : ∀ᶠ ε in 𝓝 (0 : ℝ), WardPair S τ' Δ (cv ε).1 (Matrix.of (cv ε).2)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), zsL (Φ (cv ε)) = 0 := by
  have h1 : Tendsto cv (𝓝 0) (𝓝 p₀) := h0 ▸ hcont.tendsto
  filter_upwards [h1.eventually hz, hW] with ε e1 e2
  exact (zsL_eq_zero _).2 (e1 e2)

section Derivatives

variable {S : Matrix Λ Λ ℝ} {t s' : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
  {Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ} {p₀ : (Λ → ℂ) × (Λ → Λ → ℂ)} {P : Matrix Λ Λ ℝ}
  {φ₁ φ₂ : State Λ M → Λ → ℂ} {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} {U₁ U₂ : Set (State Λ M)}

lemma add_zero_line (x w : State Λ M) : x + (0 : ℝ) • w = x := by
  rw [zero_smul, add_zero]

lemma flow_line_zero (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (hp₀ : p₀ = dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂)
    (w : State Λ M) : flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + (0 : ℝ) • w) = p₀ := by
  rw [add_zero_line, hp₀]
  exact flow_base h₁ h₂

lemma value_zero (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) (hP : P.IsSymm)
    (hp₀ : p₀ = dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂)
    (hwl : WardLines S t s' H z₁ z₂ g₁ g₂)
    (hHr : ∀ ε : ℝ, (Matrix.of (baseState H + ε • ((1, 0) : State Λ M)).2).IsHermitian)
    (hz : ∀ᶠ p in 𝓝 p₀, WardPair S (1 - s') (specGap z₁ z₂) p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p))) :
    HasZeroSums (Matrix.of (Φ p₀)) := by
  have hW := (hwl P φ₁ φ₂ Ψ₁ Ψ₂ U₁ U₂ h₁ h₂ hP _ hHr).self_of_nhds
  rw [flow_line_zero h₁ h₂ hp₀] at hW
  exact hz.self_of_nhds hW

lemma input_zero (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) (hP : P.IsSymm)
    (hp₀ : p₀ = dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂)
    (hwl : WardLines S t s' H z₁ z₂ g₁ g₂)
    (hXu : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S)))
    (hC2 : ContDiffAt ℝ 2 Φ p₀)
    (hz : ∀ᶠ p in 𝓝 p₀, WardPair S (1 - s') (specGap z₁ z₂) p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p)))
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hHV : ∀ ε : ℝ, (Matrix.of (baseState H + ε • ((0, Matrix.of.symm V) : State Λ M)).2).IsHermitian) :
    HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ ((2 * Complex.I)⁻¹ •
        (traceCoeff S t (shiftedResolvent H S t z₁ g₁) V - traceCoeff S t (shiftedResolvent H S t z₂ g₂) V),
      Matrix.of.symm (contFactorLeft S (s' - t)
          (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂)) *
        (twoRes (-(shiftedResolvent H S t z₁ g₁ * modDirection S t (shiftedResolvent H S t z₁ g₁) V *
            shiftedResolvent H S t z₁ g₁)) (shiftedResolvent H S t z₂ g₂) +
          twoRes (shiftedResolvent H S t z₁ g₁) (-(shiftedResolvent H S t z₂ g₂ *
            modDirection S t (shiftedResolvent H S t z₂ g₂) V * shiftedResolvent H S t z₂ g₂))) *
        contFactorRight S (s' - t)
          (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂)))))) := by
  obtain ⟨c', hc', hc0', -⟩ := hasDerivAt_flow_input h₁ h₂ hXu V
  have hd := hc'.self_of_nhds
  have hcv0 := flow_line_zero h₁ h₂ hp₀ (0, Matrix.of.symm V)
  have h := first_of_curve zsL (Φ := Φ)
    (c := fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • (0, Matrix.of.symm V)))
    (hcv0.symm ▸ hC2) hd
    (curve_zero hz _ hd.continuousAt hcv0 (hwl P φ₁ φ₂ Ψ₁ Ψ₂ U₁ U₂ h₁ h₂ hP _ hHV))
  rw [hcv0, hc0'] at h
  exact (zsL_eq_zero _).1 h

lemma r_zero (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) (hP : P.IsSymm)
    (hp₀ : p₀ = dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂)
    (hwl : WardLines S t s' H z₁ z₂ g₁ g₂)
    (hXu : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S)))
    (hC2 : ContDiffAt ℝ 2 Φ p₀)
    (hz : ∀ᶠ p in 𝓝 p₀, WardPair S (1 - s') (specGap z₁ z₂) p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p)))
    (hHr : ∀ ε : ℝ, (Matrix.of (baseState H + ε • ((1, 0) : State Λ M)).2).IsHermitian) :
    zsL (fderiv ℝ Φ p₀ (dataR S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) P g₁ g₂)) = 0 := by
  have hdr : HasDerivAt (fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • (1, 0)))
      (dataR S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) P g₁ g₂) 0 :=
    hasDerivAt_flow_r h₁ h₂ hXu
  have hcr0 := flow_line_zero h₁ h₂ hp₀ (1, 0)
  have h := first_of_curve zsL (Φ := Φ)
    (c := fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • (1, 0)))
    (hcr0.symm ▸ hC2) hdr
    (curve_zero hz _ hdr.continuousAt hcr0 (hwl P φ₁ φ₂ Ψ₁ Ψ₂ U₁ U₂ h₁ h₂ hP _ hHr))
  rw [hcr0] at h
  exact h

lemma second_zero (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) (hP : P.IsSymm)
    (hp₀ : p₀ = dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂)
    (hwl : WardLines S t s' H z₁ z₂ g₁ g₂)
    (hXu : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S)))
    (hC2 : ContDiffAt ℝ 2 Φ p₀)
    (hz : ∀ᶠ p in 𝓝 p₀, WardPair S (1 - s') (specGap z₁ z₂) p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p)))
    (ι : CubeDirection Λ M)
    (hHV : ∀ ε : ℝ, (Matrix.of (baseState H + ε • ((0, Matrix.of.symm (direction S ι)) : State Λ M)).2).IsHermitian) :
    zsL (fderiv ℝ (fderiv ℝ Φ) p₀
          (dataQ S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) ι)
          (dataQ S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) ι) +
        fderiv ℝ Φ p₀ (dataC S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂)
          (fderiv ℝ (fderiv ℝ φ₁) (baseState H) (0, Matrix.of.symm (direction S ι))
            (0, Matrix.of.symm (direction S ι)))
          (fderiv ℝ (fderiv ℝ φ₂) (baseState H) (0, Matrix.of.symm (direction S ι))
            (0, Matrix.of.symm (direction S ι))) ι)) = 0 := by
  obtain ⟨c', hc', hc0', hc''⟩ := hasDerivAt_flow_input h₁ h₂ hXu (direction S ι)
  have hd := hc'.self_of_nhds
  have hcv0 := flow_line_zero h₁ h₂ hp₀ (0, Matrix.of.symm (direction S ι))
  have h := second_of_curve zsL (Φ := Φ)
    (c := fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • (0, Matrix.of.symm (direction S ι))))
    (c' := c') (hcv0.symm ▸ hC2) hc' hc''
    (curve_zero hz _ hd.continuousAt hcv0 (hwl P φ₁ φ₂ Ψ₁ Ψ₂ U₁ U₂ h₁ h₂ hP _ hHV))
  rw [hcv0, hc0'] at h
  exact h

end Derivatives

/-- **The differentiation step** (proof of Lemma 6.3). -/
lemma good_of_wardPair (hres : QD.ResidualClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM0 : 0 < M)
    (S : Matrix Λ Λ ℝ) (hS : S = walkMatrix c Λ) (t s' : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hG₁ : G₁ = shiftedResolvent H S t z₁ g₁) (hG₂ : G₂ = shiftedResolvent H S t z₂ g₂)
    (hA₁ : IsUnit (shiftedArg H S t z₁ g₁)) (hfix₁ : g₁ = siteTraces G₁)
    (hJ₁ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (hA₂ : IsUnit (shiftedArg H S t z₂ g₂)) (hfix₂ : g₂ = siteTraces G₂)
    (hJ₂ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hXu : IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) (hC2 : ContDiffAt ℝ 2 Φ (dataP S t s' G₁ G₂ g₁ g₂))
    (hz : ∀ᶠ p in 𝓝 (dataP S t s' G₁ G₂ g₁ g₂),
      WardPair S (1 - s') (specGap z₁ z₂) p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p))) :
    GoodAt (dataP S t s' G₁ G₂ g₁ g₂) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂) (dataE S t s' G₁ G₂) Φ := by
  have hSnn : ∀ x y, 0 ≤ S x y := by
    rw [hS]
    exact QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg
  have hSsym : ∀ x y, S x y = S y x := by
    rw [hS]
    exact fun x y => QD.Lib.Walk.walkMatrix_symm x y
  have hwl : WardLines S t s' H z₁ z₂ g₁ g₂ := by
    intro P φ₁ φ₂ Ψ₁ Ψ₂ U₁ U₂ h₁ h₂ hP w hw
    have hX := hXu
    rw [hG₁, hG₂] at hX
    subst hS
    exact eventually_wardPair hres hc0 hc12 hbox c hc hdeg hM0 h₁ h₂ hP hX w hw
  have hbranch : ∀ P : Matrix Λ Λ ℝ, ∃ φ₁ Ψ₁ U₁ φ₂ Ψ₂ U₂, Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁ ∧
      Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂ := by
    intro P
    have a1 := hfix₁
    have b1 := hJ₁
    have a2 := hfix₂
    have b2 := hJ₂
    rw [hG₁] at a1 b1
    rw [hG₂] at a2 b2
    obtain ⟨φ₁, Ψ₁, U₁, h₁⟩ := exists_branch S P t H z₁ g₁ hA₁ a1 b1
    obtain ⟨φ₂, Ψ₂, U₂, h₂⟩ := exists_branch S P t H z₂ g₂ hA₂ a2 b2
    exact ⟨φ₁, Ψ₁, U₁, φ₂, Ψ₂, U₂, h₁, h₂⟩
  have hHr : ∀ ε : ℝ, (Matrix.of (baseState H + ε • ((1, 0) : State Λ M)).2).IsHermitian := fun ε => by
    rw [line_snd_r]
    exact hH
  have hHV : ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, V.IsHermitian → ∀ ε : ℝ,
      (Matrix.of (baseState H + ε • ((0, Matrix.of.symm V) : State Λ M)).2).IsHermitian := fun V hV ε => by
    rw [line_snd_input]
    exact hH.add (hV.smul (IsSelfAdjoint.all ε))
  have hp₀ : dataP S t s' G₁ G₂ g₁ g₂ =
      dataP S t s' (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) g₁ g₂ := by
    rw [hG₁, hG₂]
  obtain ⟨φ₁, Ψ₁, U₁, φ₂, Ψ₂, U₂, h₁, h₂⟩ := hbranch 0
  have hinput : ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, V.IsHermitian →
      HasZeroSums (Matrix.of (fderiv ℝ Φ (dataP S t s' G₁ G₂ g₁ g₂)
        ((2 * Complex.I)⁻¹ • (traceCoeff S t G₁ V - traceCoeff S t G₂ V),
          Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂) *
            (twoRes (-(G₁ * modDirection S t G₁ V * G₁)) G₂ + twoRes G₁ (-(G₂ * modDirection S t G₂ V * G₂))) *
            contFactorRight S (s' - t) (twoRes G₁ G₂))))) := by
    intro V hV
    have hX := hXu
    rw [hG₁, hG₂] at hX
    have h := input_zero h₁ h₂ Matrix.isSymm_zero hp₀ hwl hX hC2 hz V (hHV V hV)
    rw [← hG₁, ← hG₂] at h
    exact h
  refine ⟨value_zero h₁ h₂ Matrix.isSymm_zero hp₀ hwl hHr hz, hC2,
    fun ι => hinput _ (QD.Lib.Direction.isHermitian_direction S ι), fun r => ?_,
    fun H₁ hH₁ => hinput H₁ hH₁⟩
  -- the drift of the root `r`
  have hPr : (rootMatrix S r).IsSymm := Matrix.IsSymm.ext fun x y =>
    QD.Lib.Direction.rootMatrix_symm S hSsym r y x
  obtain ⟨ψ₁, Χ₁, W₁, ψ₂, Χ₂, W₂, k₁, k₂⟩ := hbranch (rootMatrix S r)
  have hX := hXu
  rw [hG₁, hG₂] at hX
  have hfirst := r_zero k₁ k₂ hPr hp₀ hwl hX hC2 hz hHr
  rw [← hG₁, ← hG₂] at hfirst
  set E₁ : CubeDirection Λ M → Λ → ℂ := fun ι => fderiv ℝ (fderiv ℝ ψ₁) (baseState H)
    (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) with hE₁
  set E₂ : CubeDirection Λ M → Λ → ℂ := fun ι => fderiv ℝ (fderiv ℝ ψ₂) (baseState H)
    (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) with hE₂
  have hsecond : ∀ ι : CubeDirection Λ M,
      zsL (fderiv ℝ (fderiv ℝ Φ) (dataP S t s' G₁ G₂ g₁ g₂) (dataQ S t s' G₁ G₂ ι) (dataQ S t s' G₁ G₂ ι) +
        fderiv ℝ Φ (dataP S t s' G₁ G₂ g₁ g₂) (dataC S t s' G₁ G₂ (E₁ ι) (E₂ ι) ι)) = 0 := by
    intro ι
    have h := second_zero k₁ k₂ hPr hp₀ hwl hX hC2 hz ι
      (hHV _ (QD.Lib.Direction.isHermitian_direction S ι))
    rw [← hG₁, ← hG₂] at h
    exact h
  have hsum := dataR_add_sum S t s' G₁ G₂ hSnn hSsym hXu r g₁ g₂ hfix₁ hfix₂ E₁ E₂
    (fun ι => by rw [hG₁]; exact (k₁.dV (direction S ι)).2.2.1)
    (fun ι => by rw [hG₂]; exact (k₂.dV (direction S ι)).2.2.1)
  have hfinal : ∀ (L : (Λ → ℂ) × (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ))
      (B : (Λ → ℂ) × (Λ → Λ → ℂ) →L[ℝ] (Λ → ℂ) × (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ))
      (a : (Λ → ℂ) × (Λ → Λ → ℂ)) (q c2 : CubeDirection Λ M → (Λ → ℂ) × (Λ → Λ → ℂ))
      (s : Finset (CubeDirection Λ M)), zsL (L a) = 0 → (∀ ι ∈ s, zsL (B (q ι) (q ι) + L (c2 ι)) = 0) →
      zsL (L (a + (1 / 2 : ℝ) • ∑ ι ∈ s, c2 ι) + (1 / 2 : ℝ) • ∑ ι ∈ s, B (q ι) (q ι)) = 0 := by
    intro L B a q c2 s ha hb
    have e : L (a + (1 / 2 : ℝ) • ∑ ι ∈ s, c2 ι) + (1 / 2 : ℝ) • ∑ ι ∈ s, B (q ι) (q ι) =
        L a + (1 / 2 : ℝ) • ∑ ι ∈ s, (B (q ι) (q ι) + L (c2 ι)) := by
      rw [map_add, map_smul, map_sum, Finset.sum_add_distrib, smul_add]
      abel
    rw [e, map_add, map_smul, map_sum, ha, Finset.sum_eq_zero hb, smul_zero, add_zero]
  refine (zsL_eq_zero _).1 ?_
  rw [← hsum]
  exact hfinal (fderiv ℝ Φ (dataP S t s' G₁ G₂ g₁ g₂)) (fderiv ℝ (fderiv ℝ Φ) (dataP S t s' G₁ G₂ g₁ g₂))
    _ (dataQ S t s' G₁ G₂) (fun ι => dataC S t s' G₁ G₂ (E₁ ι) (E₂ ι) ι) _ hfirst (fun ι _ => hsecond ι)

end QD.M2Cancellation
