module

public import QD.Proofs.FContinuation.Closed
public import QD.Lib.BranchSel
public import QD.Lib.Walk
public import QD.Lib.MatrixBasics
public import QD.Lib.Approx
public import QD.Defs.Setting.Inputs
public import QD.Lib.PropagationShared

/-!
# Proposition 11.5: the walk kernels of the pairs and the inverses at a real parameter

Source: (the distances of each pair and conjugate pair, and at a real parameter the relative error,
are at most `ε₂` up to the stop) with the proof of Lemma 11.3 (Step 2 of Lemma 11.3: "At a real parameter the inverse difference
formula gives `τ'‖𝒴 - K⁺‖ ≤ Cε₂`. Since `‖τ'K⁺(Id - S)‖ ≤ τ'`, both inverses ... are bounded"). The stop is the exit of a
closed condition. This file supplies the pieces that keep it closed:

* the selected branch and its resolvent converge along converging times and inputs (`tendsto_branchSel`);
* the walk kernel of a pair `K_s(z₁, z₂)` is continuous in the time when `0 < |m₁ m₂| < 1` (`continuousAt_walkKernel_pair`), and
  the distance from the walk is closed where `Δ + τ v_* ≠ 0` (`distFromWalk_le_of_tendsto`);
* at a real parameter the bounds `‖diag(v - v_*)𝒬‖ ≤ ε` and `τ‖X - K⁺‖ ≤ ε` (the first two terms of the distance) make the
  transform `T`, the matrix `1 - S + τTᵗT` and `1 + τX(1 - S)` invertible, quantitatively, so the relative error is closed
  (`relError_le_of_tendsto`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The selected branch converges**: along converging times and inputs where the branch exists with the bounds of the
evolution, the branch exists at the limit and the selected trace fields and resolvents converge to those of the limit. -/
theorem tendsto_branchSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {m : ℂ}
    (hm : η = 0 → m = mscBoundary E) {n : ℕ} {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t))
    (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1) {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H)) (hHerm : H.IsHermitian)
    (hbr : ∀ k, ∃ g, M4.IsStabilityBranch (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ g)
    (hev : ∀ k, M4.EvolutionCore (walkMatrix c Λ) (q k) η m n R ε₂
      (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k)))
      (branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k))) :
    (∃ g, M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g) ∧
      Tendsto (fun k => branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k)) atTop
        (𝓝 (branchSel (walkMatrix c Λ) t ⟨E, η⟩ H)) ∧
      Tendsto (fun k => shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩
          (branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k))) atTop
        (𝓝 (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ (branchSel (walkMatrix c Λ) t ⟨E, η⟩ H))) := by
  have key := fun (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) =>
    branch_limit_eq hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm (hq.comp hns) (fun k => hq01 (ns k)) ht1
      (hH.comp hns) hHerm (fun h => branchSel_spec h) (fun k => branchSel_spec (hbr (ns k))) (fun k => hev (ns k))
  obtain ⟨hb, -⟩ := key id tendsto_id
  have hpair : Tendsto (fun k => (branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k),
      shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (branchSel (walkMatrix c Λ) (q k) ⟨E, η⟩ (Hn k)))) atTop
      (𝓝 (branchSel (walkMatrix c Λ) t ⟨E, η⟩ H,
        shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ (branchSel (walkMatrix c Λ) t ⟨E, η⟩ H))) :=
    tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨-, φ, -, h1, h2⟩ := key ns hns
      exact ⟨φ, h1.prodMk_nhds h2⟩
  exact ⟨⟨_, hb⟩, (continuous_fst.tendsto _).comp hpair, (continuous_snd.tendsto _).comp hpair⟩

section Walk

variable {c : Cond}

/-- `λ(m₁, m₂) - sS` is invertible for `0 < |m₁ m₂| < 1` and `0 ≤ s ≤ 1`. -/
lemma isUnit_lam_walk (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {m₁ m₂ : ℂ} (hm0 : m₁ * m₂ ≠ 0)
    (hm1 : ‖m₁ * m₂‖ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ)) := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  exact isUnit_lam_sub hSB hB ht0 ht1 (half_lt_norm_inv_sub hm0 hm1)

/-- **The walk kernel of a pair is continuous** in the time, for `0 < |m₁ m₂| < 1`. -/
lemma continuousAt_walkKernel_pair (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {m₁ m₂ : ℂ}
    (hm0 : m₁ * m₂ ≠ 0) (hm1 : ‖m₁ * m₂‖ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m₁ m₂) t :=
  continuousAt_walkKernel (isUnit_lam_walk hc hdeg hm0 hm1 ht0 ht1)

/-- The matrix `1 - S + a` of the energy form is invertible for `a > 0`. -/
lemma isUnit_energy (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {a : ℝ} (ha : 0 < a) :
    IsUnit (1 - cplx (walkMatrix c Λ) + ((a : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)) := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have e : 1 - cplx (walkMatrix c Λ) + ((a : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) =
      (((1 / 2 + a : ℝ)) : ℂ) • (1 : Matrix Λ Λ ℂ) - (2⁻¹ : ℂ) • B := by
    rw [hSB]; push_cast; module
  have hA : ‖(2⁻¹ : ℂ) • B‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith
  have hq : (1 / 2 : ℝ) < ‖(((1 / 2 + a : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  rw [e]
  exact (QD.Lib.Walk.isUnit_and_norm_inv_le hA hq).1

/-- **The distance from the walk is closed** where the walk kernel is continuous, `Δ + τ v_* ≠ 0` and `|Δ| + τ > 0`. -/
theorem distFromWalk_le_of_tendsto (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {z₁ z₂ m₁ m₂ : ℂ} {sk : ℕ → ℝ} {s : ℝ} (hs : Tendsto sk atTop (𝓝 s)) {g₁k g₂k : ℕ → Λ → ℂ} {g₁ g₂ : Λ → ℂ}
    (hg₁ : Tendsto g₁k atTop (𝓝 g₁)) (hg₂ : Tendsto g₂k atTop (𝓝 g₂)) {Xk : ℕ → Matrix Λ Λ ℂ} {X : Matrix Λ Λ ℂ}
    (hX : Tendsto Xk atTop (𝓝 X)) {ε : ℝ} (hε : 0 ≤ ε) (hs1 : ∀ k, sk k ≤ 1)
    (hK : ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m₁ m₂) s)
    (hden : specGap z₁ z₂ + ((1 - s : ℝ) : ℂ) * vStarPair m₁ m₂ ≠ 0) (hpos : 0 < ‖specGap z₁ z₂‖ + (1 - s))
    (h : ∀ k, distFromWalk (walkMatrix c Λ) 𝒬 (sk k) z₁ z₂ m₁ m₂ (g₁k k) (g₂k k) (Xk k) ≤ ENNReal.ofReal ε) :
    distFromWalk (walkMatrix c Λ) 𝒬 s z₁ z₂ m₁ m₂ g₁ g₂ X ≤ ENNReal.ofReal ε := by
  unfold distFromWalk at h ⊢
  have hτ : Tendsto (fun k => 1 - sk k) atTop (𝓝 (1 - s)) := tendsto_const_nhds.sub hs
  have hv : Tendsto (fun k => traceGap (g₁k k) (g₂k k)) atTop (𝓝 (traceGap g₁ g₂)) := by
    unfold traceGap
    exact tendsto_pi_nhds.2 fun x => ((tendsto_pi_nhds.1 hg₁ x).sub (tendsto_pi_nhds.1 hg₂ x)).div_const _
  exact distOpp_le_of_tendsto _ 𝒬 _ _ hε hτ hv tendsto_const_nhds hX (hK.tendsto.comp hs) hden
    (isUnit_energy hc hdeg hpos) (fun k => by linarith [hs1 k]) h

/-- `Re(a/(2i) + τ b/(2i)) > 0` when `Im a, Im b ≥ 0`, `τ ≥ 0` and `Im a + τ Im b > 0`: the denominator `Δ + τ v_*`. -/
lemma specGap_add_ne_zero {a b : ℂ} {τ : ℝ} (h : 0 < a.im + τ * b.im) :
    a / (2 * Complex.I) + ((τ : ℝ) : ℂ) * (b / (2 * Complex.I)) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have e : ∀ w : ℂ, (w / (2 * Complex.I)).re = w.im / 2 := fun w => by
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
    simp [Complex.mul_re]
    ring
  rw [Complex.add_re, Complex.re_ofReal_mul, e, e, Complex.zero_re] at hre
  linarith

end Walk

section Real

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The two first terms of the distance are at most its bound. -/
lemma distOpp_parts {S : Matrix σ σ ℝ} {𝒬 : Matrix σ σ ℂ} {τ : ℝ} {Δ vStar : ℂ} {v v' : σ → ℂ} {X X' : Matrix σ σ ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (h : distOpp S 𝒬 τ Δ vStar v X v' X' ≤ ENNReal.ofReal ε) :
    matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬) ≤ ε ∧ (τ + ‖Δ‖) * matOpNorm (X - X') ≤ ε := by
  have hA := matOpNorm_nonneg (Matrix.diagonal (fun x => v x - v' x) * 𝒬)
  have hB : 0 ≤ (τ + ‖Δ‖) * matOpNorm (X - X') := mul_nonneg (by positivity) (matOpNorm_nonneg _)
  have := (split_le_ofReal hA hB hε h).1
  exact ⟨by linarith, by linarith⟩

/-- **The transform at `Δ = 0` is invertible**, close to the identity, when `‖diag(v - v_*)𝒬‖ < |v_*|`. -/
lemma transformT_zero_near {𝒬 : Matrix σ σ ℂ} {τ : ℝ} (hτ : 0 < τ) {vStar : ℂ} (hv : vStar ≠ 0) {v : σ → ℂ}
    {d : ℝ} (hD : matOpNorm (Matrix.diagonal (fun x => v x - vStar) * 𝒬) ≤ d * ‖vStar‖) :
    ‖transformT 𝒬 τ 0 vStar v - 1‖ ≤ d := by
  have e : transformT 𝒬 τ 0 vStar v - 1 = vStar⁻¹ • (Matrix.diagonal (fun x => v x - vStar) * 𝒬) := by
    unfold transformT
    have hτ' : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
    rw [zero_add, div_mul_cancel_left₀ hτ', add_sub_cancel_left, inv_eq_one_div]
  rw [e, norm_smul, norm_inv, ← matOpNorm_eq_norm]
  have hn : 0 < ‖vStar‖ := norm_pos_iff.2 hv
  rw [inv_mul_le_iff₀ hn]
  linarith

end Real

section RealWalk

variable {c : Cond}

/-- `1 - S + τ Tᵗ T` is invertible for `τ > 0` and `‖T - 1‖ ≤ d < 1/3`. -/
lemma isUnit_one_sub_add_formP (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    {T : Matrix Λ Λ ℂ} {d : ℝ} (hT : ‖T - 1‖ ≤ d) (hd : d < 1 / 3) :
    IsUnit (1 - cplx (walkMatrix c Λ) + ((τ : ℝ) : ℂ) • (Tᵀ * T)) := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  set D := T - 1 with hDdef
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hT
  have hTD : T = 1 + D := by rw [hDdef]; abel
  have hDt : ‖Dᵀ‖ ≤ d := (QD.Lib.MatrixBasics.norm_transpose_le_self D).trans hT
  have hP : ‖Tᵀ * T - 1‖ ≤ 3 * d := by
    have e : Tᵀ * T - 1 = Dᵀ + D + Dᵀ * D := by
      rw [hTD, Matrix.transpose_add, Matrix.transpose_one]; noncomm_ring
    rw [e]
    calc ‖Dᵀ + D + Dᵀ * D‖ ≤ ‖Dᵀ‖ + ‖D‖ + ‖Dᵀ‖ * ‖D‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
      _ ≤ d + d + d * d := by gcongr
      _ ≤ 3 * d := by nlinarith
  have e : 1 - cplx (walkMatrix c Λ) + ((τ : ℝ) : ℂ) • (Tᵀ * T) =
      (((1 / 2 + τ : ℝ)) : ℂ) • (1 : Matrix Λ Λ ℂ) - ((2⁻¹ : ℂ) • B - ((τ : ℝ) : ℂ) • (Tᵀ * T - 1)) := by
    rw [hSB]; push_cast; module
  have hA : ‖(2⁻¹ : ℂ) • B - ((τ : ℝ) : ℂ) • (Tᵀ * T - 1)‖ ≤ 1 / 2 + τ * (3 * d) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left hP hτ.le
  have hq : 1 / 2 + τ * (3 * d) < ‖(((1 / 2 + τ : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  rw [e]
  exact (QD.Lib.Walk.isUnit_and_norm_inv_le hA hq).1

/-- `𝒦 + τ = T^{-t}(1 - S + τTᵗT)T⁻¹` is invertible with `T` and `1 - S + τTᵗT`. -/
lemma isUnit_refK_add {S : Matrix Λ Λ ℝ} {τ : ℝ} {T : Matrix Λ Λ ℂ} (hT : IsUnit T)
    (hP : IsUnit (1 - cplx S + ((τ : ℝ) : ℂ) • (Tᵀ * T))) : IsUnit (refK S T + ((τ : ℝ) : ℂ) • 1) := by
  have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have h1 : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv T hTd, Matrix.transpose_one]
  have e : refK S T + ((τ : ℝ) : ℂ) • 1 = (T⁻¹)ᵀ * (1 - cplx S + ((τ : ℝ) : ℂ) • (Tᵀ * T)) * T⁻¹ := by
    unfold refK
    have h2 : (T⁻¹)ᵀ * (((τ : ℝ) : ℂ) • (Tᵀ * T)) * T⁻¹ = ((τ : ℝ) : ℂ) • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_nonsing_inv T hTd]
    rw [Matrix.mul_add, Matrix.add_mul, h2]
  have hi : IsUnit T⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hT
  have hit : IsUnit (T⁻¹)ᵀ := (Matrix.isUnit_transpose _).2 hi
  rw [e]
  exact (hit.mul hP).mul hi

/-- **`1 + τX(1 - S)` is invertible at a real parameter**: `K⁺ = (1 - sS)⁻¹`, `τ‖X - K⁺‖ ≤ ε` and `ε + 2τ < 1` (the paper's
`‖τK⁺(1 - S)‖ ≤ 2τ`). -/
lemma isUnit_one_add_transfer (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) {X : Matrix Λ Λ ℂ} {ε : ℝ}
    (hX : (1 - s) * ‖X - ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ))⁻¹‖ ≤ ε)
    (hsmall : ε + 2 * (1 - s) < 1) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx (walkMatrix c Λ)))) := by
  obtain ⟨B, hSB, hB, hS1, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  set S := cplx (walkMatrix c Λ)
  set τ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  have hsS : ‖(s : ℂ) • S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_of_le_one_right hs0 hS1
  obtain ⟨hKu, hKn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hsS (by rw [norm_one]; exact hs1)
  set K := ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S)⁻¹ with hKdef
  rw [norm_one] at hKn
  have hKd : IsUnit ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hKu
  have hKinv : K * ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S) = 1 := Matrix.nonsing_inv_mul _ hKd
  -- `K(1 - S) = 1 - τ K S`
  have eK : K * (1 - S) = 1 - (τ : ℂ) • (K * S) := by
    have : K - (s : ℂ) • (K * S) = 1 := by
      rw [← hKinv, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    rw [Matrix.mul_sub, Matrix.mul_one, hτdef, ← this]; push_cast; module
  have h1S : ‖1 - S‖ ≤ 1 := by
    have e : 1 - S = (2⁻¹ : ℂ) • (1 - B) := by rw [hSB]; module
    rw [e, norm_smul, norm_inv, Complex.norm_ofNat]
    have : ‖1 - B‖ ≤ 2 := (norm_sub_le _ _).trans (by
      have := QD.Lib.Approx.norm_one_le (n := Λ); linarith [hB])
    linarith
  have hKS : ‖K * (1 - S)‖ ≤ 2 := by
    rw [eK]
    have hτK : ‖(τ : ℂ) • (K * S)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      calc τ * ‖K * S‖ ≤ τ * (‖K‖ * ‖S‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ.le
        _ ≤ τ * ((1 - s)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [hτdef, mul_one, mul_inv_cancel₀ hτ.ne']
    calc ‖1 - (τ : ℂ) • (K * S)‖ ≤ ‖(1 : Matrix Λ Λ ℂ)‖ + ‖(τ : ℂ) • (K * S)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add QD.Lib.Approx.norm_one_le hτK
      _ = 2 := by norm_num
  have hA : ‖((τ : ℝ) : ℂ) • (X * (1 - S))‖ ≤ ε + 2 * τ := by
    have e : ((τ : ℝ) : ℂ) • (X * (1 - S)) = ((τ : ℝ) : ℂ) • ((X - K) * (1 - S)) + ((τ : ℝ) : ℂ) • (K * (1 - S)) := by
      rw [← smul_add, ← Matrix.add_mul, sub_add_cancel]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      calc τ * ‖(X - K) * (1 - S)‖ ≤ τ * (‖X - K‖ * 1) :=
            mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1S (norm_nonneg _))) hτ.le
        _ ≤ ε := by rw [mul_one]; exact hX
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      nlinarith
  have e : 1 + ((τ : ℝ) : ℂ) • (X * (1 - S)) = (1 : ℂ) • (1 : Matrix Λ Λ ℂ) - -(((τ : ℝ) : ℂ) • (X * (1 - S))) := by
    rw [one_smul, sub_neg_eq_add]
  rw [e]
  exact (QD.Lib.Walk.isUnit_and_norm_inv_le (q := ε + 2 * τ) (by rw [norm_neg]; exact hA) (lt_of_lt_of_eq (by linarith) norm_one.symm)).1

end RealWalk

section RelError

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The reference form `𝒰_τ` converges where `T` and `𝒦 + τ` are invertible. -/
lemma tendsto_refU (S : Matrix σ σ ℝ) {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ)) {Tk : ℕ → Matrix σ σ ℂ}
    {T : Matrix σ σ ℂ} (hT : Tendsto Tk atTop (𝓝 T)) (hTu : IsUnit T) (hKu : IsUnit (refK S T + ((τ : ℝ) : ℂ) • 1)) :
    Tendsto (fun k => refU S (τk k) (Tk k)) atTop (𝓝 (refU S τ T)) := by
  have hTi := tendsto_inv_of_isUnit hT hTu
  have hK : Tendsto (fun k => refK S (Tk k)) atTop (𝓝 (refK S T)) :=
    (((continuous_id.matrix_transpose.tendsto _).comp hTi).mul tendsto_const_nhds).mul hTi
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) atTop (𝓝 ((τ : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hKτ := tendsto_inv_of_isUnit (hK.add (hτc.smul_const (1 : Matrix σ σ ℂ))) hKu
  unfold refU refF
  exact (((continuous_id.matrix_transpose.tendsto _).comp hT).mul (hK.mul hKτ)).mul hT

/-- The transfer `𝓕_τ` converges where `1 + τX(1 - S)` is invertible. -/
lemma tendsto_transfer (S : Matrix σ σ ℝ) {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ)) {Xk : ℕ → Matrix σ σ ℂ}
    {X : Matrix σ σ ℂ} (hX : Tendsto Xk atTop (𝓝 X)) (hu : IsUnit (1 + ((τ : ℝ) : ℂ) • (X * (1 - cplx S)))) :
    Tendsto (fun k => transfer S (τk k) (Xk k)) atTop (𝓝 (transfer S τ X)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) atTop (𝓝 ((τ : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hi := tendsto_inv_of_isUnit (tendsto_const_nhds.add (hτc.smul (hX.mul tendsto_const_nhds))) hu
  unfold transfer
  exact tendsto_const_nhds.sub (hi.mul (hτc.smul hX))

/-- **The relative error is closed** where `T`, `𝒦 + τ` and `1 + τX(1 - S)` are invertible at the limit. -/
theorem relError_le_of_tendsto (S : Matrix σ σ ℝ) {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ))
    {Tk Xk : ℕ → Matrix σ σ ℂ} {T X : Matrix σ σ ℂ} (hT : Tendsto Tk atTop (𝓝 T)) (hX : Tendsto Xk atTop (𝓝 X))
    {ε : ℝ} (hε : 0 ≤ ε) (hTu : IsUnit T) (hKu : IsUnit (refK S T + ((τ : ℝ) : ℂ) • 1))
    (hFu : IsUnit (1 + ((τ : ℝ) : ℂ) • (X * (1 - cplx S))))
    (h : ∀ k, relError S (τk k) (Tk k) (Xk k) ≤ ENNReal.ofReal ε) : relError S τ T X ≤ ENNReal.ofReal ε := by
  have hU := tendsto_refU S hτ hT hTu hKu
  have hC : Tendsto (fun k => comparisonC (Tk k) (transfer S (τk k) (Xk k))) atTop
      (𝓝 (comparisonC T (transfer S τ X))) := by
    unfold comparisonC
    exact (((continuous_id.matrix_transpose.tendsto _).comp hT).mul (tendsto_transfer S hτ hX hFu)).mul hT
  exact relNorm_le_of_tendsto hU (hC.sub hU) tendsto_const_nhds (fun _ => hε) h

end RelError

end QD.FContinuation
