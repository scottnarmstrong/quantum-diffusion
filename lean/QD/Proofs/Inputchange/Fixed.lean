module

public import QD.Proofs.Inputchange.Perturb
public import QD.Lib.Approx

/-!
# Proposition 12.3: the fixed point for the perturbed input (Step 1)

See `Perturb.lean`. `exists_perturbed`: from a base solution `g` of the input `H` with `‖G‖ ≤ N` and `‖𝓘‖_{∞→∞} ≤ K`, and a
perturbation `‖E‖ ≤ ε` with `ε K N⁴` small, the shifted equation of `H + E` has the solution `g + b` with `‖b‖_∞ ≤ 4KN²ε`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A base solution with the bounds used by the perturbation. -/
structure Base (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) (N K : ℝ) :
    Prop where
  arg : IsUnit (shiftedArg H S s z g)
  eqn : ∀ x, g x = siteTrace (shiftedResolvent H S s z g) x
  norm : ‖shiftedResolvent H S s z g‖ ≤ N
  jac : IsUnit (1 - ((1 - s : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))
  rows : ∀ x, ∑ y, ‖(1 - ((1 - s : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))⁻¹ x y‖ ≤ K

lemma siteTrace_sub (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace (Z - Z') x = siteTrace Z x - siteTrace Z' x := by
  simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma siteTrace_smul (c : ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace (c • Z) x = c * siteTrace Z x := by
  simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The difference of the site traces of two trial resolvents. -/
lemma trace_diff {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {τ : ℂ} {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {b b' : Λ → ℂ} (hb : IsUnit (A + (E - τ • orbDiag (cplx S *ᵥ b))))
    (hb' : IsUnit (A + (E - τ • orbDiag (cplx S *ᵥ b')))) (x : Λ) :
    siteTrace (A + (E - τ • orbDiag (cplx S *ᵥ b)))⁻¹ x - siteTrace (A + (E - τ • orbDiag (cplx S *ᵥ b')))⁻¹ x =
      τ * (twoRes (A + (E - τ • orbDiag (cplx S *ᵥ b)))⁻¹ (A + (E - τ • orbDiag (cplx S *ᵥ b')))⁻¹ *ᵥ
        (cplx S *ᵥ (b - b'))) x := by
  set P := A + (E - τ • orbDiag (cplx S *ᵥ b))
  set P' := A + (E - τ • orbDiag (cplx S *ᵥ b'))
  have hP := (Matrix.isUnit_iff_isUnit_det P).1 hb
  have hP' := (Matrix.isUnit_iff_isUnit_det P').1 hb'
  have e1 : P⁻¹ - P'⁻¹ = P⁻¹ * (P' - P) * P'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP', Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  have e2 : P' - P = τ • orbDiag (cplx S *ᵥ (b - b')) := by
    rw [Matrix.mulVec_sub, QD.Lib.Approx.orbDiag_sub', smul_sub]
    simp only [P, P']
    abel
  rw [← siteTrace_sub, e1, e2, Matrix.mul_smul, Matrix.smul_mul]
  rw [siteTrace_smul, QD.Lib.siteTrace_mul_orbDiag_mul]

/-- The absolute row sums of `𝒳(Z₁, Z₂) - 𝒳(G, G)` for `Z₁, Z₂` near `G`. -/
lemma rows_twoRes_sub_le (hM : 0 < M) (Z₁ Z₂ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N a : ℝ} (h1 : ‖Z₁ - G‖ ≤ a)
    (h2 : ‖Z₂‖ ≤ 2 * N) (hG : ‖G‖ ≤ N) (h3 : ‖Z₂ - G‖ ≤ a) (x : Λ) :
    ∑ y, ‖(twoRes Z₁ Z₂ - twoRes G G) x y‖ ≤ 3 * N * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  rw [QD.Lib.Approx.twoRes_sub_tel Z₁ G Z₂ G]
  calc ∑ y, ‖(twoRes (Z₁ - G) Z₂ + twoRes G (Z₂ - G)) x y‖
      ≤ ∑ y, (‖twoRes (Z₁ - G) Z₂ x y‖ + ‖twoRes G (Z₂ - G) x y‖) :=
        Finset.sum_le_sum fun y _ => norm_add_le _ _
    _ ≤ ‖Z₁ - G‖ * ‖Z₂‖ + ‖G‖ * ‖Z₂ - G‖ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (row_twoRes_le hM _ _ x) (row_twoRes_le hM _ _ x)
    _ ≤ a * (2 * N) + N * a := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) ha)
        (mul_le_mul hG h3 (norm_nonneg _) ((norm_nonneg _).trans hG))
    _ = 3 * N * a := by ring

/-- The step of the iteration through the frozen Jacobian `Jc = 1 - τ X S`, `I = Jc⁻¹`. -/
lemma jac_step {I X Y : Matrix Λ Λ ℂ} {S : Matrix Λ Λ ℝ} {τ : ℂ} (hIJ : I * (1 - τ • (X * cplx S)) = 1) (w : Λ → ℂ) :
    w - I *ᵥ (w - τ • (Y *ᵥ (cplx S *ᵥ w))) = I *ᵥ (τ • ((Y - X) *ᵥ (cplx S *ᵥ w))) := by
  have hw : w = I *ᵥ ((1 - τ • (X * cplx S)) *ᵥ w) := by rw [Matrix.mulVec_mulVec, hIJ, Matrix.one_mulVec]
  have hJw : (1 - τ • (X * cplx S)) *ᵥ w = w - τ • (X *ᵥ (cplx S *ᵥ w)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  calc w - I *ᵥ (w - τ • (Y *ᵥ (cplx S *ᵥ w)))
      = I *ᵥ ((1 - τ • (X * cplx S)) *ᵥ w) - I *ᵥ (w - τ • (Y *ᵥ (cplx S *ᵥ w))) := by rw [← hw]
    _ = I *ᵥ (τ • ((Y - X) *ᵥ (cplx S *ᵥ w))) := by
        rw [← Matrix.mulVec_sub, hJw, Matrix.sub_mulVec, smul_sub]
        congr 1
        abel

/-- The site traces of a matrix in the sup norm. -/
lemma norm_siteTraces_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖fun x => siteTrace Z x‖ ≤ ‖Z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun x => QD.Lib.SiteBounds.norm_siteTrace_le Z x

/-- **The perturbed solution.** -/
theorem exists_perturbed (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1)
    {s : ℝ} (hs : s ≤ 1) {H E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {g : Λ → ℂ} {N K ε : ℝ}
    (hB : Base H S s z g N K) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hE : ‖E‖ ≤ ε)
    (h1 : (ε + (1 - s) * (4 * K * N ^ 2 * ε)) * N ≤ 1 / 2)
    (h2 : K * ((1 - s) * (3 * N * (2 * N ^ 2 * (ε + (1 - s) * (4 * K * N ^ 2 * ε))))) ≤ 1 / 2) :
    ∃ b : Λ → ℂ, ‖b‖ ≤ 4 * K * N ^ 2 * ε ∧ SolvesShifted (H + E) S s z (g + b) ∧
      ‖shiftedResolvent (H + E) S s z (g + b)‖ ≤ 2 * N ∧
      ‖shiftedResolvent (H + E) S s z (g + b) - shiftedResolvent H S s z g‖ ≤
        2 * N ^ 2 * (ε + (1 - s) * (4 * K * N ^ 2 * ε)) := by
  have hτ : 0 ≤ 1 - s := by linarith
  have hN : 0 ≤ N := (norm_nonneg _).trans hB.norm
  set ρ := 4 * K * N ^ 2 * ε with hρ
  set u := ε + (1 - s) * ρ with hu
  have hρ0 : 0 ≤ ρ := by positivity
  set A := shiftedArg H S s z g with hA
  set D : (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun b => E - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ b)
    with hD
  have hDn : ∀ b : Λ → ℂ, ‖b‖ ≤ ρ → ‖D b‖ ≤ u := by
    intro b hb
    refine (norm_sub_le _ _).trans (add_le_add hE ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left ((norm_orbDiag_le _).trans ((norm_cplx_mulVec_le hS0 hS1 b).trans hb)) hτ
  have hF : ∀ b : Λ → ℂ, ‖b‖ ≤ ρ → IsUnit (A + D b) ∧ ‖(A + D b)⁻¹‖ ≤ 2 * N ∧
      (A + D b)⁻¹ - A⁻¹ = -((A + D b)⁻¹ * D b * A⁻¹) ∧ ‖(A + D b)⁻¹ - A⁻¹‖ ≤ 2 * N ^ 2 * u :=
    fun b hb => inv_add_facts A (D b) hB.arg hB.norm (hDn b hb) h1
  set G := shiftedResolvent H S s z g with hG
  have hGA : G = A⁻¹ := rfl
  set X := twoRes G G with hX
  set Jc := 1 - ((1 - s : ℝ) : ℂ) • (X * cplx S) with hJc
  set I := Jc⁻¹ with hI
  have hJ := (Matrix.isUnit_iff_isUnit_det Jc).1 hB.jac
  have hIJ : I * Jc = 1 := Matrix.nonsing_inv_mul _ hJ
  have hJI : Jc * I = 1 := Matrix.mul_nonsing_inv _ hJ
  set tr : (Λ → ℂ) → Λ → ℂ := fun b x => siteTrace (A + D b)⁻¹ x with htr
  set Φ : (Λ → ℂ) → Λ → ℂ := fun b => b - I *ᵥ (g + b - tr b) with hΦ
  have hrows : ∀ v : Λ → ℂ, ‖I *ᵥ v‖ ≤ K * ‖v‖ := norm_mulVec_le_rows I hB.rows
  have hlip : ∀ b b' : Λ → ℂ, ‖b‖ ≤ ρ → ‖b'‖ ≤ ρ → ‖Φ b - Φ b'‖ ≤ 1 / 2 * ‖b - b'‖ := by
    intro b b' hb hb'
    obtain ⟨u1, -, -, d1⟩ := hF b hb
    obtain ⟨u2, n2, -, d2⟩ := hF b' hb'
    set Y := twoRes (A + D b)⁻¹ (A + D b')⁻¹ with hY
    have htr : tr b - tr b' = ((1 - s : ℝ) : ℂ) • (Y *ᵥ (cplx S *ᵥ (b - b'))) := by
      funext x
      exact trace_diff u1 u2 x
    have e : Φ b - Φ b' = (b - b') - I *ᵥ ((b - b') - ((1 - s : ℝ) : ℂ) • (Y *ᵥ (cplx S *ᵥ (b - b')))) := by
      rw [← htr, show (b - b') - (tr b - tr b') = (g + b - tr b) - (g + b' - tr b') by abel,
        Matrix.mulVec_sub]
      simp only [hΦ]
      abel
    rw [e, jac_step hIJ]
    have hYX : ∀ x, ∑ y, ‖(Y - X) x y‖ ≤ 3 * N * (2 * N ^ 2 * u) :=
      rows_twoRes_sub_le hM _ _ G (N := N) d1 n2 hB.norm d2
    refine (hrows _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have h3 := norm_mulVec_le_rows (Y - X) hYX (cplx S *ᵥ (b - b'))
    have h4 := norm_cplx_mulVec_le hS0 hS1 (b - b')
    have h5 : 0 ≤ 3 * N * (2 * N ^ 2 * u) := by positivity
    calc K * ((1 - s) * ‖(Y - X) *ᵥ (cplx S *ᵥ (b - b'))‖)
        ≤ K * ((1 - s) * (3 * N * (2 * N ^ 2 * u) * ‖b - b'‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans ?_) hτ) hK
          exact mul_le_mul_of_nonneg_left h4 h5
      _ = K * ((1 - s) * (3 * N * (2 * N ^ 2 * u))) * ‖b - b'‖ := by ring
      _ ≤ 1 / 2 * ‖b - b'‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hΦ0 : ‖Φ 0‖ ≤ ρ / 2 := by
    have hD0 : D 0 = E := by
      have h0 : (orbDiag (cplx S *ᵥ (0 : Λ → ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
        ext p q
        simp [orbDiag, Matrix.diagonal]
      simp only [hD, h0, smul_zero, sub_zero]
    have hu0 : ε * N ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hN) h1
    obtain ⟨-, -, -, d0⟩ := inv_add_facts A (D 0) hB.arg hB.norm (hD0 ▸ hE) hu0
    have e : Φ 0 = I *ᵥ (fun x => siteTrace ((A + D 0)⁻¹ - A⁻¹) x) := by
      have : g + 0 - tr 0 = -fun x => siteTrace ((A + D 0)⁻¹ - A⁻¹) x := by
        funext x
        simp only [add_zero, Pi.sub_apply, Pi.neg_apply, siteTrace_sub, htr]
        rw [hB.eqn x]
        change siteTrace A⁻¹ x - _ = _
        ring
      simp only [hΦ, this, Matrix.mulVec_neg, zero_sub, neg_neg]
    rw [e]
    refine (hrows _).trans ((mul_le_mul_of_nonneg_left ((norm_siteTraces_le _).trans d0) hK).trans_eq ?_)
    rw [hρ]
    ring
  set B := Metric.closedBall (0 : Λ → ℂ) ρ with hBall
  have hmaps : Set.MapsTo Φ B B := by
    intro b hb
    rw [hBall, Metric.mem_closedBall, dist_zero_right] at hb ⊢
    have := hlip b 0 hb (by rw [norm_zero]; exact hρ0)
    rw [sub_zero] at this
    calc ‖Φ b‖ = ‖(Φ b - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ b - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖b‖ + ρ / 2 := add_le_add this hΦ0
      _ ≤ ρ := by linarith
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ B B) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun b b' => ?_⟩
    have hb : dist (b : Λ → ℂ) 0 ≤ ρ := b.2
    have hb' : dist (b' : Λ → ℂ) 0 ≤ ρ := b'.2
    rw [dist_zero_right] at hb hb'
    change dist (Φ b) (Φ b') ≤ ((1 / 2 : NNReal) : ℝ) * dist (b : Λ → ℂ) b'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip b b' hb hb'
  obtain ⟨b, hbB, hfix, -⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hcon
    (Metric.mem_closedBall_self hρ0)
    (edist_ne_top _ _)
  rw [hBall, Metric.mem_closedBall, dist_zero_right] at hbB
  obtain ⟨hU, hn, -, hd⟩ := hF b hbB
  have harg : shiftedArg (H + E) S s z (g + b) = A + D b := shiftedArg_add H E S s z g b
  have hres : shiftedResolvent (H + E) S s z (g + b) = (A + D b)⁻¹ := by rw [shiftedResolvent, harg]
  refine ⟨b, hbB, ⟨harg ▸ hU, fun x => ?_⟩, hres ▸ hn, hres ▸ hd⟩
  have h0 : I *ᵥ (g + b - tr b) = 0 := by
    have := hfix
    rw [Function.IsFixedPt, hΦ] at this
    simpa using this
  have h1' : g + b - tr b = 0 := by
    rw [← Matrix.one_mulVec (g + b - tr b), ← hJI, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have := congrFun h1' x
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  rw [this, hres]

end QD.Inputchange
