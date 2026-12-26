module

public import QD.Proofs.Inputchange.Piece
public import QD.Proofs.Inputchange.Lattice
public import QD.Proofs.Inputchange.Fixed
public import QD.Lib.SiteTrace
public import QD.Lib.SupDist

/-!
# Proposition 12.3: one step of the telescoping

"Differentiating the trace equation and then the inverse gives `ġ = -𝓘⟨GVG⟩`, `Ġ = -G(V - τ diag(Sġ))G`" ((12.6)).
Here the same identities hold for a finite step from the input `H` to `H + P`, with solutions `g₀`, `g₁`:
* `res_step`: `G₁ - G₀ = -G₁(P - τ diag(S(g₁ - g₀)))G₀`;
* `trace_step`: `(1 - τ𝒳(G₁, G₀)S)(g₁ - g₀) = -⟨G₁PG₀⟩` (the mixed Jacobian);
* `mixed_jac`: the mixed Jacobian is invertible with inverse of norm at most `4` when it is close to the Jacobian at `g₀`;
* `jac_conj_sub_le`, `ConjData.norm_twoRes_mixed_sub_le`: its conjugation defect is small, as in `Conj.lean`;
* `vec_decay`: a decaying inverse applied to a vector localized at `o` gives a vector localized at `o`, at half the slope.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The difference of the arguments of two shifted resolvents. -/
lemma arg_step (H P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g₀ g₁ : Λ → ℂ) :
    shiftedArg (H + P) S s z g₁ - shiftedArg H S s z g₀ = P - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ (g₁ - g₀)) := by
  have h := shiftedArg_add H P S s z g₀ (g₁ - g₀)
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

/-- The second resolvent identity. -/
lemma inv_sub_inv {A₀ A₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₀ : IsUnit A₀) (h₁ : IsUnit A₁) :
    A₁⁻¹ - A₀⁻¹ = -(A₁⁻¹ * ((A₁ - A₀) * A₀⁻¹)) := by
  have d₀ := (Matrix.isUnit_iff_isUnit_det _).1 h₀
  have d₁ := (Matrix.isUnit_iff_isUnit_det _).1 h₁
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ d₀, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ d₁, Matrix.one_mul, neg_sub]

/-- **The resolvent identity of one step.** -/
lemma res_step {H P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g₀ g₁ : Λ → ℂ}
    (h₀ : SolvesShifted H S s z g₀) (h₁ : SolvesShifted (H + P) S s z g₁) :
    shiftedResolvent (H + P) S s z g₁ - shiftedResolvent H S s z g₀ =
      -(shiftedResolvent (H + P) S s z g₁ *
        ((P - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ (g₁ - g₀))) * shiftedResolvent H S s z g₀)) := by
  simp only [shiftedResolvent]
  rw [inv_sub_inv h₀.1 h₁.1, arg_step]

/-- **The trace identity of one step** with the mixed Jacobian `1 - τ𝒳(G₁, G₀)S`. -/
lemma trace_step {H P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g₀ g₁ : Λ → ℂ}
    (h₀ : SolvesShifted H S s z g₀) (h₁ : SolvesShifted (H + P) S s z g₁) :
    (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent (H + P) S s z g₁) (shiftedResolvent H S s z g₀) * cplx S)) *ᵥ
      (g₁ - g₀) = -fun x => siteTrace (shiftedResolvent (H + P) S s z g₁ * (P * shiftedResolvent H S s z g₀)) x := by
  have hG := res_step h₀ h₁
  set G₀ := shiftedResolvent H S s z g₀
  set G₁ := shiftedResolvent (H + P) S s z g₁
  set τ : ℂ := ((1 - s : ℝ) : ℂ)
  set f := cplx S *ᵥ (g₁ - g₀)
  have e : G₁ * ((P - τ • orbDiag f) * G₀) = G₁ * (P * G₀) - τ • (G₁ * orbDiag f * G₀) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc G₁ (orbDiag f) G₀]
  rw [e, neg_sub] at hG
  funext x
  have hx : (g₁ - g₀) x = siteTrace (G₁ - G₀) x := by
    rw [siteTrace_sub, Pi.sub_apply, ← h₁.2 x, ← h₀.2 x]
  rw [hG, siteTrace_sub, siteTrace_smul, QD.Lib.siteTrace_mul_orbDiag_mul] at hx
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, hx]
  ring

/-- **The mixed Jacobian is invertible** when it is close to an invertible Jacobian. -/
lemma mixed_jac {X₀ Xm : Matrix Λ Λ ℂ} {S : Matrix Λ Λ ℝ} {τ : ℂ} (hu : IsUnit (1 - τ • (X₀ * cplx S)))
    (hn : ‖(1 - τ • (X₀ * cplx S))⁻¹‖ ≤ 2) (hS : ‖cplx S‖ ≤ 1) (hd : ‖τ‖ * ‖Xm - X₀‖ ≤ 1 / 4) :
    IsUnit (1 - τ • (Xm * cplx S)) ∧ ‖(1 - τ • (Xm * cplx S))⁻¹‖ ≤ 4 := by
  have e : 1 - τ • (Xm * cplx S) = (1 - τ • (X₀ * cplx S)) + -(τ • ((Xm - X₀) * cplx S)) := by
    rw [Matrix.sub_mul, smul_sub]
    abel
  have hD : ‖-(τ • ((Xm - X₀) * cplx S))‖ ≤ 1 / 4 := by
    rw [norm_neg, norm_smul]
    refine le_trans ?_ hd
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hS))
      (norm_nonneg _)
  have h := inv_add_facts _ _ hu hn hD (by norm_num)
  rw [e]
  exact ⟨h.1, h.2.1.trans_eq (by norm_num)⟩

/-- The conjugation defect of a Jacobian `1 - τXS` from that of `X`. -/
lemma jac_conj_sub_le {X : Matrix Λ Λ ℂ} {S : Matrix Λ Λ ℝ} (hS : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1)
    (hS1 : ‖cplx S‖ ≤ 1) {κ τ a c : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hX : ‖X‖ ≤ c) (o : Λ) (hXd : ‖wt κ o * X * wt' κ o - X‖ ≤ a) :
    ‖wt κ o * (1 - (τ : ℂ) • (X * cplx S)) * wt' κ o - (1 - (τ : ℂ) • (X * cplx S))‖ ≤ τ * (a * 5 + c * (4 * κ)) := by
  set D := wt κ o
  set D' := wt' κ o
  have e : D * (1 - (τ : ℂ) • (X * cplx S)) * D' - (1 - (τ : ℂ) • (X * cplx S)) =
      -((τ : ℂ) • ((D * X * D' - X) * (D * cplx S * D') + X * (D * cplx S * D' - cplx S))) := by
    have hDD : D' * D = 1 := wt'_mul_wt κ o
    have e1 : D * (X * cplx S) * D' = D * X * D' * (D * cplx S * D') := by
      calc D * (X * cplx S) * D' = D * X * (D' * D) * cplx S * D' := by
            rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, wt_mul_wt', Matrix.mul_smul, Matrix.smul_mul, e1,
      Matrix.sub_mul, Matrix.mul_sub]
    simp only [smul_add, smul_sub]
    abel
  rw [e, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  have hSd := norm_wt_conj_walk_sub_le hS hκ hκ1 o
  have hSd' : ‖D * cplx S * D' - cplx S‖ ≤ 4 * κ := hSd.trans (by nlinarith)
  have hSn : ‖D * cplx S * D'‖ ≤ 5 := by
    have := norm_le_insert' (D * cplx S * D') (cplx S)
    nlinarith
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hXd hSn (norm_nonneg _) ha))
    ((norm_mul_le _ _).trans (mul_le_mul hX hSd' (norm_nonneg _) hc)))

/-- `ConjData` at a smaller slope. -/
lemma ConjData.mono {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ} (h : ConjData Z κ b₁ b₂) {κ' : ℝ}
    (h0 : 0 ≤ κ') (hκ : κ' ≤ κ) : ConjData Z κ' b₁ b₂ := by
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans h.off
  have hs : 4 * κ' * b₁ ≤ 4 * κ * b₁ := by
    have := mul_le_mul_of_nonneg_right hκ hb₁
    linarith
  exact ⟨h.range, h.unit, h0, hκ.trans h.κ1, h.b₂0, h.off, h.inv, hs.trans h.small⟩

/-- The conjugation defect of the mixed two-resolvent matrix `𝒳(G₁, G₀)`. -/
lemma ConjData.norm_twoRes_mixed_sub_le (hM : 0 < M) {Z₀ Z₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ}
    (h₁ : ConjData Z₁ κ b₁ b₂) (h₀ : ConjData Z₀ κ b₁ b₂) (o : Λ) :
    ‖wt κ o * twoRes Z₁⁻¹ Z₀⁻¹ * wt' κ o - twoRes Z₁⁻¹ Z₀⁻¹‖ ≤ 2 * b₂ * (4 * κ * b₁) * b₂ * b₂ := by
  rw [wt_twoRes_wt', QD.Lib.Approx.twoRes_sub_tel, sub_self]
  have e : twoRes (Z₁⁻¹ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 0 = 0 := by
    ext x y
    simp [twoRes]
  rw [e, add_zero]
  exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul
    (norm_owt_conj_inv_sub_le h₁.range h₁.unit h₁.κ0 h₁.κ1 h₁.b₂0 h₁.off h₁.inv h₁.small o) h₀.inv (norm_nonneg _)
    (by have := h₁.b₂0; have := h₁.κ0; have := (norm_nonneg _).trans h₁.off; positivity))

/-- **A decaying matrix maps a vector localized at `o` to a vector localized at `o`**, at half the slope. -/
lemma vec_decay {A : Matrix Λ Λ ℂ} {b : Λ → ℂ} {c K κ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hA : ∀ x y, ‖A x y‖ ≤ c * Real.exp (-(κ * supDist x.1 y.1))) (o : Λ)
    (hb : ∀ y, ‖b y‖ ≤ K * Real.exp (-(2 * κ * supDist y.1 o.1))) (r : ℕ) (x : Λ) :
    ‖(A *ᵥ b) x‖ ≤ c * K * (((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ * r))) *
      Real.exp (-(κ * supDist x.1 o.1)) := by
  have hterm : ∀ y, ‖A x y * b y‖ ≤ c * K * Real.exp (-(κ * supDist x.1 o.1)) * Real.exp (-(κ * supDist o.1 y.1)) := by
    intro y
    rw [norm_mul]
    have htri : (supDist x.1 o.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 o.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
    have hsym : (supDist o.1 y.1 : ℝ) = supDist y.1 o.1 := by rw [QD.Lib.SupDist.supDist_comm]
    have hexp : Real.exp (-(κ * supDist x.1 y.1)) * Real.exp (-(2 * κ * supDist y.1 o.1)) ≤
        Real.exp (-(κ * supDist x.1 o.1)) * Real.exp (-(κ * supDist o.1 y.1)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hsym]
      have h1 := mul_le_mul_of_nonneg_left htri hκ
      rw [mul_add] at h1
      linarith
    calc ‖A x y‖ * ‖b y‖ ≤ (c * Real.exp (-(κ * supDist x.1 y.1))) * (K * Real.exp (-(2 * κ * supDist y.1 o.1))) :=
          mul_le_mul (hA x y) (hb y) (norm_nonneg _) (by positivity)
      _ = c * K * (Real.exp (-(κ * supDist x.1 y.1)) * Real.exp (-(2 * κ * supDist y.1 o.1))) := by ring
      _ ≤ c * K * (Real.exp (-(κ * supDist x.1 o.1)) * Real.exp (-(κ * supDist o.1 y.1))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  calc ‖(A *ᵥ b) x‖ ≤ ∑ y : Λ, c * K * Real.exp (-(κ * supDist x.1 o.1)) * Real.exp (-(κ * supDist o.1 y.1)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hterm y)
    _ = c * K * Real.exp (-(κ * supDist x.1 o.1)) * ∑ y : Λ, Real.exp (-(κ * supDist o.1 y.1)) := by
        rw [Finset.mul_sum]
    _ ≤ c * K * Real.exp (-(κ * supDist x.1 o.1)) *
          (((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ * r))) :=
        mul_le_mul_of_nonneg_left (sum_exp_le o.1 hκ r) (by positivity)
    _ = _ := by ring

/-- The walk moves a localized vector by at most one site. -/
lemma walk_vec_decay {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1)
    (hS : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) {f : Λ → ℂ} {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ) (o : Λ)
    (hf : ∀ y, ‖f y‖ ≤ K * Real.exp (-(κ * supDist y.1 o.1))) (x : Λ) :
    ‖(cplx S *ᵥ f) x‖ ≤ K * Real.exp κ * Real.exp (-(κ * supDist x.1 o.1)) := by
  have hterm : ∀ y, ‖cplx S x y * f y‖ ≤ S x y * (K * Real.exp κ * Real.exp (-(κ * supDist x.1 o.1))) := by
    intro y
    rw [norm_mul, cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hS0 x y)]
    by_cases h0 : S x y = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ((hf y).trans ?_) (hS0 x y)
    have htri : (supDist x.1 o.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 o.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
    have h1 : (supDist x.1 y.1 : ℝ) ≤ 1 := by exact_mod_cast hS x y h0
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have h2 := mul_le_mul_of_nonneg_left htri hκ
    have h3 := mul_le_mul_of_nonneg_left h1 hκ
    rw [mul_add] at h2
    linarith
  calc ‖(cplx S *ᵥ f) x‖ = ‖∑ y, cplx S x y * f y‖ := by simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ y, S x y * (K * Real.exp κ * Real.exp (-(κ * supDist x.1 o.1))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hterm y)
    _ = _ := by rw [← Finset.sum_mul, hS1 x, one_mul]

/-- **A localized site function gives a localized diagonal**: `|fₓ| ≤ K e^{-2κ|x-o|}` gives `OLoc κ o K (diag f)`. -/
lemma oLoc_orbDiag {f : Λ → ℂ} {K κ : ℝ} (hK : 0 ≤ K) (o : Λ)
    (hf : ∀ x, ‖f x‖ ≤ K * Real.exp (-(2 * κ * supDist x.1 o.1))) :
    OLoc κ o K (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  rw [oLoc_iff, owt_eq, orbDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h := norm_orbDiag_le (M := M) fun x : Λ => ((Real.exp (2 * κ * supDist x.1 o.1) : ℝ) : ℂ) * f x
  rw [orbDiag] at h
  have e : (fun p : Λ × Fin M => ((Real.exp (κ * supDist p.1.1 o.1) : ℝ) : ℂ) * f p.1 *
      ((Real.exp (κ * supDist p.1.1 o.1) : ℝ) : ℂ)) =
      fun p : Λ × Fin M => ((Real.exp (2 * κ * supDist p.1.1 o.1) : ℝ) : ℂ) * f p.1 := by
    funext p
    rw [mul_comm _ (f p.1), mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  rw [e]
  refine h.trans ((pi_norm_le_iff_of_nonneg hK).2 fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (2 * κ * supDist x.1 o.1) * ‖f x‖ ≤
        Real.exp (2 * κ * supDist x.1 o.1) * (K * Real.exp (-(2 * κ * supDist x.1 o.1))) :=
        mul_le_mul_of_nonneg_left (hf x) (Real.exp_pos _).le
    _ = K := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end QD.Inputchange
