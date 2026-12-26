module

public import QD.Proofs.M2Cancellation.Family
public import QD.Lib.Walk

/-!
# The perturbed data `(v, 𝒴)` as a function of `(r, H)`, and its derivatives

proof of Lemma 6.3. From two branches of the perturbed resolvent the pair `(v, 𝒴)` is formed, with
`𝒮₁ = (s'-s)S - rP` in the continuation. It satisfies the Ward identities at `τ'` for Hermitian inputs (`ResidualClaim`), its value
at
the given data is the datum of the lemma, and its derivatives along the lines in `r` and in an input direction are computed.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.M2Cancellation

open QD.Lib.ContinuationDeriv QD.Lib.LineCurve

open QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S P : Matrix Λ Λ ℝ) (t s' : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- `X = 𝒳(G₁, G₂)` at the state `x`. -/
@[expose] noncomputable def flowX (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) : Matrix Λ Λ ℂ :=
  twoRes (Matrix.of (Ψ₁ x)) (Matrix.of (Ψ₂ x))

/-- The matrix `𝒮₁ = (s'-t)S - rP` of the continuation at the state `x = (r, H')`. -/
@[expose] noncomputable def flowΦ (x : State Λ M) : Matrix Λ Λ ℂ :=
  cplx ((s' - t) • S - x.1 • P)

/-- The pair `(v, 𝒴)` at the state `x`. -/
@[expose] noncomputable def flow (φ₁ φ₂ : State Λ M → Λ → ℂ) (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) :
    (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (φ₁ x - φ₂ x),
    toEntriesL ((1 - flowX Ψ₁ Ψ₂ x * flowΦ S P t s' x)⁻¹ * flowX Ψ₁ Ψ₂ x))

/-- The right factor through the left one, `𝓡' = 1 + δ S 𝓡 X`. -/
lemma contFactorRight_eq (δ : ℝ) (X : Matrix Λ Λ ℂ) (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    contFactorRight S δ X = 1 + (δ : ℂ) • cplx S * (contFactorLeft S δ X * X) ∧
      contFactorLeft S δ X * X = continuation S δ X ∧ X * contFactorRight S δ X = continuation S δ X := by
  obtain ⟨hu, he⟩ := QD.Lib.ContinuationMap.continuation_swap S δ X h
  have e1 : contFactorLeft S δ X * X = X * contFactorRight S δ X := he
  refine ⟨?_, rfl, he.symm⟩
  have e2 : (1 - (δ : ℂ) • (cplx S * X)) * contFactorRight S δ X = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add, Matrix.mul_assoc] at e2
  rw [e1, Matrix.smul_mul]
  exact e2

lemma flowΦ_zero (x : State Λ M) (hx : x.1 = 0) : flowΦ S P t s' x = ((s' - t : ℝ) : ℂ) • cplx S := by
  rw [flowΦ, hx, cplx_shift_zero]

lemma line_fst_input (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ε : ℝ) :
    (baseState H + ε • ((0, Matrix.of.symm V) : State Λ M)).1 = 0 := by
  simp [baseState]

lemma line_fst_r (ε : ℝ) : (baseState H + ε • ((1, 0) : State Λ M)).1 = ε := by
  simp [baseState]

lemma line_snd_r (ε : ℝ) : Matrix.of (baseState H + ε • ((1, 0) : State Λ M)).2 = H := by
  change Matrix.of (Matrix.of.symm H + ε • (0 : Λ × Fin M → Λ × Fin M → ℂ)) = H
  rw [smul_zero, add_zero, Equiv.apply_symm_apply]

lemma line_snd_input (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ε : ℝ) :
    Matrix.of (baseState H + ε • ((0, Matrix.of.symm V) : State Λ M)).2 = H + ε • V := rfl

variable {S P t s' H} {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ} {φ₁ φ₂ : State Λ M → Λ → ℂ}
  {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} {U₁ U₂ : Set (State Λ M)}

/-- The derivative of `X` along a line, near the given data. -/
lemma eventually_hasDerivAt_flowX (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (w : State Λ M) : ∀ᶠ ε : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => flowX Ψ₁ Ψ₂ (baseState H + ε • w))
      (twoRes (ofL (fderiv ℝ Ψ₁ (baseState H + ε • w) w)) (ofL (Ψ₂ (baseState H + ε • w))) +
        twoRes (ofL (Ψ₁ (baseState H + ε • w))) (ofL (fderiv ℝ Ψ₂ (baseState H + ε • w) w))) ε := by
  filter_upwards [eventually_hasDerivAt_line h₁.isOpen h₁.smoothΨ h₁.mem w,
    eventually_hasDerivAt_line h₂.isOpen h₂.smoothΨ h₂.mem w] with ε e1 e2
  exact hasDerivAt_twoRes (ofL.hasFDerivAt.comp_hasDerivAt ε e1) (ofL.hasFDerivAt.comp_hasDerivAt ε e2)

lemma flowX_base (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) :
    flowX Ψ₁ Ψ₂ (baseState H) = twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) := by
  rw [flowX, h₁.valueΨ, h₂.valueΨ]

/-- The value of `(v, 𝒴)` at the given data. -/
lemma flow_base (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂) :
    flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H) = (traceGap g₁ g₂, Matrix.of.symm
      (continuation S (s' - t) (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂)))) := by
  refine Prod.ext ?_ ?_
  · funext x
    change (2 * Complex.I)⁻¹ * (φ₁ (baseState H) x - φ₂ (baseState H) x) = (g₁ x - g₂ x) / (2 * Complex.I)
    rw [h₁.value, h₂.value, div_eq_inv_mul]
  · change Matrix.of.symm _ = Matrix.of.symm _
    rw [flowX_base h₁ h₂, flowΦ_zero S P t s' _ rfl, Matrix.mul_smul]
    rfl

/-- The invertibility of the continuation persists near the given data. -/
lemma eventually_good (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (hX : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S)))
    (w : State Λ M) : ∀ᶠ ε : ℝ in 𝓝 0, baseState H + ε • w ∈ U₁ ∧ baseState H + ε • w ∈ U₂ ∧
      IsUnit (1 - flowX Ψ₁ Ψ₂ (baseState H + ε • w) * flowΦ S P t s' (baseState H + ε • w)) := by
  have h0 : baseState H + (0 : ℝ) • w = baseState H := by rw [zero_smul, add_zero]
  have hl : ContinuousAt (fun ε : ℝ => baseState H + ε • w) 0 := (QD.Lib.LineDeriv.hasDerivAt_add_smul (baseState H) w 0).continuousAt
  have m1 : ∀ᶠ ε : ℝ in 𝓝 0, baseState H + ε • w ∈ U₁ :=
    hl.preimage_mem_nhds (by rw [h0]; exact h₁.isOpen.mem_nhds h₁.mem)
  have m2 : ∀ᶠ ε : ℝ in 𝓝 0, baseState H + ε • w ∈ U₂ :=
    hl.preimage_mem_nhds (by rw [h0]; exact h₂.isOpen.mem_nhds h₂.mem)
  have cX : ContinuousAt (fun ε : ℝ => flowX Ψ₁ Ψ₂ (baseState H + ε • w)) 0 :=
    (eventually_hasDerivAt_flowX h₁ h₂ w).self_of_nhds.continuousAt
  have cΦ : ContinuousAt (fun ε : ℝ => flowΦ S P t s' (baseState H + ε • w)) 0 := by
    have e : (fun ε : ℝ => flowΦ S P t s' (baseState H + ε • w)) =
        fun ε : ℝ => ((s' - t : ℝ) : ℂ) • cplx S - (((baseState H + ε • w : State Λ M).1 : ℝ) : ℂ) • cplx P := by
      funext ε
      rw [flowΦ, QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul, QD.Lib.Cplx.cplx_smul]
    rw [e]
    exact continuousAt_const.sub
      ((Complex.continuous_ofReal.continuousAt.comp (continuous_fst.continuousAt.comp hl)).smul continuousAt_const)
  have cA : ContinuousAt (fun ε : ℝ => 1 - flowX Ψ₁ Ψ₂ (baseState H + ε • w) *
      flowΦ S P t s' (baseState H + ε • w)) 0 := continuousAt_const.sub (cX.mul cΦ)
  have m3 := cA.preimage_mem_nhds (Units.isOpen.mem_nhds (by
    change IsUnit _
    rw [h0, flowX_base h₁ h₂, flowΦ_zero S P t s' _ rfl, Matrix.mul_smul]
    exact hX))
  filter_upwards [m1, m2, m3] with ε e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- **The Ward identities along the family** (`ResidualClaim` with `Φ₀ = (1-t)S - rP`, `Φ₁ = (s'-t)S - rP`).
-/
lemma eventually_wardPair (hres : QD.ResidualClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (h₁ : Branch (walkMatrix c Λ) P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch (walkMatrix c Λ) P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (hP : P.IsSymm)
    (hX : IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁)
      (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂) * cplx (walkMatrix c Λ))))
    (w : State Λ M) (hH : ∀ ε : ℝ, (Matrix.of (baseState H + ε • w).2).IsHermitian) :
    ∀ᶠ ε : ℝ in 𝓝 0, WardPair (walkMatrix c Λ) (1 - s') (specGap z₁ z₂)
      (flow (walkMatrix c Λ) P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)).1
      (Matrix.of (flow (walkMatrix c Λ) P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)).2) := by
  set S := walkMatrix c Λ with hS
  have hSsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  filter_upwards [eventually_good h₁ h₂ hX w] with ε he
  obtain ⟨hU₁, hU₂, hu⟩ := he
  set x := baseState H + ε • w with hx
  obtain ⟨a1, b1, c1⟩ := h₁.solves x hU₁
  obtain ⟨a2, b2, c2⟩ := h₂.solves x hU₂
  have hΦ₀ : ((1 - t) • S - x.1 • P).IsSymm := (hSsymm.smul _).sub (hP.smul _)
  have hΦ₁ : ((s' - t) • S - x.1 • P).IsSymm := (hSsymm.smul _).sub (hP.smul _)
  have hdiff : ((1 - t) • S - x.1 • P) - ((s' - t) • S - x.1 • P) = (1 - s') • walkMatrix c Λ := by
    rw [← hS, sub_sub_sub_cancel_right, ← sub_smul]
    congr 1
    ring
  have hX1 : twoRes (shiftArg ((1 - t) • S) P z₁ x (φ₁ x))⁻¹ (shiftArg ((1 - t) • S) P z₂ x (φ₂ x))⁻¹ =
      flowX Ψ₁ Ψ₂ x := by
    rw [flowX, b1, b2]
  have h := hres cstar hc0 hc12 Λ hΛ c hc hdeg M hM (Matrix.of x.2) (hH ε) _ _ hΦ₀ hΦ₁ (1 - s') hdiff
    z₁ z₂ (φ₁ x) (φ₂ x)
    ⟨a1, fun y => (congrFun c1 y).trans (by rw [b1]; rfl)⟩
    ⟨a2, fun y => (congrFun c2 y).trans (by rw [b2]; rfl)⟩
  change IsUnit (1 - twoRes (shiftArg ((1 - t) • S) P z₁ x (φ₁ x))⁻¹ (shiftArg ((1 - t) • S) P z₂ x (φ₂ x))⁻¹ *
      cplx ((s' - t) • S - x.1 • P)) → WardPair S (1 - s') (specGap z₁ z₂) (traceGap (φ₁ x) (φ₂ x))
    ((1 - twoRes (shiftArg ((1 - t) • S) P z₁ x (φ₁ x))⁻¹ (shiftArg ((1 - t) • S) P z₂ x (φ₂ x))⁻¹ *
      cplx ((s' - t) • S - x.1 • P))⁻¹ * twoRes (shiftArg ((1 - t) • S) P z₁ x (φ₁ x))⁻¹
        (shiftArg ((1 - t) • S) P z₂ x (φ₂ x))⁻¹) at h
  rw [hX1] at h
  have hv : traceGap (φ₁ x) (φ₂ x) = (flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ x).1 := by
    funext y
    change (φ₁ x y - φ₂ x y) / (2 * Complex.I) = (2 * Complex.I)⁻¹ * (φ₁ x y - φ₂ x y)
    rw [div_eq_inv_mul]
  rw [hv] at h
  exact h hu

/-- The derivative of `(v, 𝒴)` in `r`. -/
lemma hasDerivAt_flow_r (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (hX : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S))) :
    let G₁ := shiftedResolvent H S t z₁ g₁
    let G₂ := shiftedResolvent H S t z₂ g₂
    let X := twoRes G₁ G₂
    let R := contFactorLeft S (s' - t) X
    let R' := contFactorRight S (s' - t) X
    let Y := continuation S (s' - t) X
    let d₁ := -(traceSolve S t G₁ *ᵥ siteTraces (G₁ * orbDiag (cplx P *ᵥ g₁) * G₁))
    let d₂ := -(traceSolve S t G₂ *ᵥ siteTraces (G₂ * orbDiag (cplx P *ᵥ g₂) * G₂))
    let Gr₁ := -(G₁ * (orbDiag (cplx P *ᵥ g₁) - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ d₁)) * G₁)
    let Gr₂ := -(G₂ * (orbDiag (cplx P *ᵥ g₂) - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ d₂)) * G₂)
    HasDerivAt (fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • (1, 0)))
      ((2 * Complex.I)⁻¹ • (d₁ - d₂),
        Matrix.of.symm (R * (twoRes Gr₁ G₂ + twoRes G₁ Gr₂) * R' - Y * cplx P * Y)) 0 := by
  intro G₁ G₂ X R R' Y d₁ d₂ Gr₁ Gr₂
  set w : State Λ M := (1, 0)
  have h0 : baseState H + (0 : ℝ) • w = baseState H := by rw [zero_smul, add_zero]
  have hφ : ∀ {z : ℂ} {g : Λ → ℂ} {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
      {U : Set (State Λ M)}, Branch S P t H z g φ Ψ U →
      HasDerivAt (fun ε : ℝ => φ (baseState H + ε • w)) (fderiv ℝ φ (baseState H) w) 0 := by
    intro z g φ Ψ U h
    have e := (eventually_hasDerivAt_line h.isOpen h.smoothφ h.mem w).self_of_nhds
    rwa [h0] at e
  have hv := ((hφ h₁).sub (hφ h₂)).const_smul (2 * Complex.I)⁻¹
  rw [h₁.dr.1, h₂.dr.1] at hv
  have hXd := (eventually_hasDerivAt_flowX h₁ h₂ w).self_of_nhds
  rw [h0] at hXd
  have hΨ₁ : ofL (fderiv ℝ Ψ₁ (baseState H) w) = Gr₁ := h₁.dr.2
  have hΨ₂ : ofL (fderiv ℝ Ψ₂ (baseState H) w) = Gr₂ := h₂.dr.2
  have hG₁ : ofL (Ψ₁ (baseState H)) = G₁ := h₁.valueΨ
  have hG₂ : ofL (Ψ₂ (baseState H)) = G₂ := h₂.valueΨ
  rw [hΨ₁, hΨ₂, hG₁, hG₂] at hXd
  have hΦd : HasDerivAt (fun ε : ℝ => flowΦ S P t s' (baseState H + ε • w)) (-cplx P) 0 := by
    have e : (fun ε : ℝ => flowΦ S P t s' (baseState H + ε • w)) =
        fun ε : ℝ => ((s' - t : ℝ) : ℂ) • cplx S - ε • cplx P := by
      funext ε
      rw [flowΦ, line_fst_r, QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul, QD.Lib.Cplx.cplx_smul, Complex.coe_smul ε]
    rw [e]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (cplx P)).const_sub (((s' - t : ℝ) : ℂ) • cplx S)
    rw [one_smul] at h
    exact h
  have hbX : flowX Ψ₁ Ψ₂ (baseState H + (0 : ℝ) • w) = X := by rw [h0]; exact flowX_base h₁ h₂
  have hbΦ : flowΦ S P t s' (baseState H + (0 : ℝ) • w) = ((s' - t : ℝ) : ℂ) • cplx S := by
    rw [h0]
    exact flowΦ_zero S P t s' _ rfl
  have hu : IsUnit (1 - flowX Ψ₁ Ψ₂ (baseState H + (0 : ℝ) • w) * flowΦ S P t s' (baseState H + (0 : ℝ) • w)) := by
    rw [hbX, hbΦ, Matrix.mul_smul]
    exact hX
  have hY := (hasDerivAt_cont hXd hΦd hu).2
  rw [hbX, hbΦ, Matrix.mul_smul] at hY
  obtain ⟨hR', hRX, -⟩ := contFactorRight_eq S (s' - t) X hX
  have hY' : HasDerivAt (fun ε : ℝ => (1 - flowX Ψ₁ Ψ₂ (baseState H + ε • w) *
      flowΦ S P t s' (baseState H + ε • w))⁻¹ * flowX Ψ₁ Ψ₂ (baseState H + ε • w))
      (R * (twoRes Gr₁ G₂ + twoRes G₁ Gr₂) * R' - Y * cplx P * Y) 0 := by
    refine hY.congr_deriv ?_
    change R * (twoRes Gr₁ G₂ + twoRes G₁ Gr₂) * (1 + ((s' - t : ℝ) : ℂ) • cplx S * (R * X)) +
      R * X * -cplx P * (R * X) = _
    rw [← hR', show R * X = Y from hRX, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  exact hv.prodMk (toEntriesL.hasFDerivAt.comp_hasDerivAt 0 hY')

/-- The first two derivatives of `(v, 𝒴)` along an input direction. -/
lemma hasDerivAt_flow_input (h₁ : Branch S P t H z₁ g₁ φ₁ Ψ₁ U₁) (h₂ : Branch S P t H z₂ g₂ φ₂ Ψ₂ U₂)
    (hX : IsUnit (1 - ((s' - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z₁ g₁) (shiftedResolvent H S t z₂ g₂) * cplx S)))
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    let G₁ := shiftedResolvent H S t z₁ g₁
    let G₂ := shiftedResolvent H S t z₂ g₂
    let X := twoRes G₁ G₂
    let R := contFactorLeft S (s' - t) X
    let R' := contFactorRight S (s' - t) X
    let G₁' := -(G₁ * modDirection S t G₁ V * G₁)
    let G₂' := -(G₂ * modDirection S t G₂ V * G₂)
    let w : State Λ M := (0, Matrix.of.symm V)
    let E₁ := fderiv ℝ (fderiv ℝ φ₁) (baseState H) w w
    let E₂ := fderiv ℝ (fderiv ℝ φ₂) (baseState H) w w
    let F₁ := (2 : ℝ) • (G₁ * modDirection S t G₁ V * G₁ * modDirection S t G₁ V * G₁) +
      ((1 - t : ℝ) : ℂ) • (G₁ * orbDiag (cplx S *ᵥ E₁) * G₁)
    let F₂ := (2 : ℝ) • (G₂ * modDirection S t G₂ V * G₂ * modDirection S t G₂ V * G₂) +
      ((1 - t : ℝ) : ℂ) • (G₂ * orbDiag (cplx S *ᵥ E₂) * G₂)
    let N := twoRes G₁' G₂ + twoRes G₁ G₂'
    let X'' := twoRes F₁ G₂ + twoRes G₁' G₂' + (twoRes G₁' G₂' + twoRes G₁ F₂)
    ∃ c' : ℝ → (Λ → ℂ) × (Λ → Λ → ℂ),
      (∀ᶠ ε : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)) (c' ε) ε) ∧
      c' 0 = ((2 * Complex.I)⁻¹ • (traceCoeff S t G₁ V - traceCoeff S t G₂ V), Matrix.of.symm (R * N * R')) ∧
      HasDerivAt c' ((2 * Complex.I)⁻¹ • (E₁ - E₂),
        Matrix.of.symm (R * X'' * R' + (2 : ℝ) • (R * N * (((s' - t : ℝ) : ℂ) • cplx S) * R * N * R'))) 0 := by
  intro G₁ G₂ X R R' G₁' G₂' w E₁ E₂ F₁ F₂ N X''
  set A : Matrix Λ Λ ℂ := ((s' - t : ℝ) : ℂ) • cplx S with hA
  have h0 : baseState H + (0 : ℝ) • w = baseState H := by rw [zero_smul, add_zero]
  have hΦ : ∀ ε : ℝ, flowΦ S P t s' (baseState H + ε • w) = A := fun ε =>
    flowΦ_zero S P t s' _ (line_fst_input H V ε)
  set Xf : ℝ → Matrix Λ Λ ℂ := fun ε => flowX Ψ₁ Ψ₂ (baseState H + ε • w) with hXf
  set X' : ℝ → Matrix Λ Λ ℂ := fun ε =>
    twoRes (ofL (fderiv ℝ Ψ₁ (baseState H + ε • w) w)) (ofL (Ψ₂ (baseState H + ε • w))) +
      twoRes (ofL (Ψ₁ (baseState H + ε • w))) (ofL (fderiv ℝ Ψ₂ (baseState H + ε • w) w)) with hX'
  set Rf : ℝ → Matrix Λ Λ ℂ := fun ε => (1 - Xf ε * A)⁻¹ with hRf
  set D : ℝ → (Λ → ℂ) := fun ε =>
    (2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ (baseState H + ε • w) w - fderiv ℝ φ₂ (baseState H + ε • w) w) with hD
  -- the derivative of `𝒴` near the base point
  have hYnear : ∀ᶠ ε : ℝ in 𝓝 0, HasDerivAt (fun ε => Rf ε * Xf ε) (Rf ε * X' ε * (1 + A * (Rf ε * Xf ε))) ε ∧
      HasDerivAt Rf (Rf ε * (X' ε * A) * Rf ε) ε := by
    filter_upwards [eventually_good h₁ h₂ hX w, eventually_hasDerivAt_flowX h₁ h₂ w] with ε hg hXd
    have hu := hg.2.2
    rw [hΦ] at hu
    have h := hasDerivAt_cont (Φ := fun _ => A) hXd (hasDerivAt_const ε A) hu
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
    exact ⟨h.2, h.1⟩
  refine ⟨fun ε => (D ε, toEntriesL (Rf ε * X' ε * (1 + A * (Rf ε * Xf ε)))), ?_, ?_, ?_⟩
  · filter_upwards [hYnear, eventually_hasDerivAt_line h₁.isOpen h₁.smoothφ h₁.mem w,
      eventually_hasDerivAt_line h₂.isOpen h₂.smoothφ h₂.mem w] with ε hY e1 e2
    have hv := (e1.sub e2).const_smul (2 * Complex.I)⁻¹
    have hflow : (fun ε : ℝ => flow S P t s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + ε • w)) =
        fun ε : ℝ => ((2 * Complex.I)⁻¹ • (φ₁ (baseState H + ε • w) - φ₂ (baseState H + ε • w)),
          toEntriesL (Rf ε * Xf ε)) := by
      funext ε
      rw [flow, hΦ]
    rw [hflow]
    exact hv.prodMk (toEntriesL.hasFDerivAt.comp_hasDerivAt ε hY.1)
  all_goals
    have hΨ₁ : ofL (fderiv ℝ Ψ₁ (baseState H) w) = G₁' := (h₁.dV V).2.1
    have hΨ₂ : ofL (fderiv ℝ Ψ₂ (baseState H) w) = G₂' := (h₂.dV V).2.1
    have hG₁ : ofL (Ψ₁ (baseState H)) = G₁ := h₁.valueΨ
    have hG₂ : ofL (Ψ₂ (baseState H)) = G₂ := h₂.valueΨ
    have hXf0 : Xf 0 = X := by
      change flowX Ψ₁ Ψ₂ (baseState H + (0 : ℝ) • w) = X
      rw [h0]
      exact flowX_base h₁ h₂
    have hX'0 : X' 0 = N := by
      change twoRes (ofL (fderiv ℝ Ψ₁ (baseState H + (0 : ℝ) • w) w)) (ofL (Ψ₂ (baseState H + (0 : ℝ) • w))) +
        twoRes (ofL (Ψ₁ (baseState H + (0 : ℝ) • w))) (ofL (fderiv ℝ Ψ₂ (baseState H + (0 : ℝ) • w) w)) = N
      rw [h0, hΨ₁, hΨ₂, hG₁, hG₂]
    have hRf0 : Rf 0 = R := by
      change (1 - Xf 0 * A)⁻¹ = R
      rw [hXf0, hA, Matrix.mul_smul]
      rfl
    obtain ⟨hR', hRX, -⟩ := contFactorRight_eq S (s' - t) X hX
    have hR'0 : 1 + A * (Rf 0 * Xf 0) = R' := by
      rw [hRf0, hXf0]
      exact hR'.symm
  · have hD0 : D 0 = (2 * Complex.I)⁻¹ • (traceCoeff S t G₁ V - traceCoeff S t G₂ V) := by
      change (2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ (baseState H + (0 : ℝ) • w) w -
        fderiv ℝ φ₂ (baseState H + (0 : ℝ) • w) w) = _
      rw [h0, (h₁.dV V).1, (h₂.dV V).1]
    refine Prod.ext hD0 ?_
    change Matrix.of.symm (Rf 0 * X' 0 * (1 + A * (Rf 0 * Xf 0))) = _
    rw [hR'0, hRf0, hX'0]
  · have hDd : HasDerivAt D ((2 * Complex.I)⁻¹ • (E₁ - E₂)) 0 :=
      ((hasDerivAt_fderiv_line h₁.isOpen h₁.smoothφ h₁.mem w).sub
        (hasDerivAt_fderiv_line h₂.isOpen h₂.smoothφ h₂.mem w)).const_smul (2 * Complex.I)⁻¹
    have hΨd : ∀ {z : ℂ} {g : Λ → ℂ} {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
        {U : Set (State Λ M)}, Branch S P t H z g φ Ψ U →
        HasDerivAt (fun ε : ℝ => ofL (Ψ (baseState H + ε • w))) (ofL (fderiv ℝ Ψ (baseState H) w)) 0 ∧
          HasDerivAt (fun ε : ℝ => ofL (fderiv ℝ Ψ (baseState H + ε • w) w))
            (ofL (fderiv ℝ (fderiv ℝ Ψ) (baseState H) w w)) 0 := by
      intro z g φ Ψ U h
      have e := (eventually_hasDerivAt_line h.isOpen h.smoothΨ h.mem w).self_of_nhds
      rw [h0] at e
      exact ⟨ofL.hasFDerivAt.comp_hasDerivAt 0 e,
        ofL.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_fderiv_line h.isOpen h.smoothΨ h.mem w)⟩
    have hF₁ : ofL (fderiv ℝ (fderiv ℝ Ψ₁) (baseState H) w w) = F₁ := (h₁.dV V).2.2.2
    have hF₂ : ofL (fderiv ℝ (fderiv ℝ Ψ₂) (baseState H) w w) = F₂ := (h₂.dV V).2.2.2
    have hX'd : HasDerivAt X' X'' 0 := by
      have h := (hasDerivAt_twoRes (hΨd h₁).2 (hΨd h₂).1).add (hasDerivAt_twoRes (hΨd h₁).1 (hΨd h₂).2)
      simp only [h0] at h
      rw [hF₁, hF₂, hΨ₁, hΨ₂, hG₁, hG₂] at h
      exact h
    have hYd := hYnear.self_of_nhds.1
    have hRd := hYnear.self_of_nhds.2
    have hfac : HasDerivAt (fun ε => 1 + A * (Rf ε * Xf ε)) (A * (R * N * R')) 0 := by
      have h := (hYd.const_mul A).const_add 1
      rw [hR'0, hRf0, hX'0] at h
      exact h
    have hZ := (hRd.mul hX'd).mul hfac
    simp only [Pi.mul_apply] at hZ
    rw [hR'0, hRf0, hX'0] at hZ
    have hZ' : HasDerivAt (fun ε => Rf ε * X' ε * (1 + A * (Rf ε * Xf ε)))
        (R * X'' * R' + (2 : ℝ) • (R * N * A * R * N * R')) 0 := by
      refine hZ.congr_deriv ?_
      rw [two_smul]
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel
    exact hDd.prodMk (toEntriesL.hasFDerivAt.comp_hasDerivAt 0 hZ')

end QD.M2Cancellation
