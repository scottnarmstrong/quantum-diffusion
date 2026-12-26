module

public import QD.Proofs.Propagation.Distance
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.PropagationShared
public import QD.Lib.DistOppLimit

/-!
# Proposition 11.1: the opposite-sign distance bound of the common stop is closed

proof of Proposition 11.1 (the common stop includes the distance bounds; Definition 8.10). For the pair
`(z₁, z̄₂)` of the statement, `Re(Δ + τ v_*) > 0`: at `η > 0`, `Re Δ = η` and `Re v_* = (Im m(z₁) + Im m(z₂))/2 > 0`; at a real
parameter `Δ = 0`, `v_* = Im m_sc(E + i0) > 0` and `τ > 0` (`s_fin < 1`). The walk kernel `K_s(m(z₁), m(z̄₂))` is continuous in
`s`. Hence the distance bound passes to limits (`distOpp_le_of_tendsto`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The lower value `m(z̄)` of the statement. -/
noncomputable def mscLowOf (z : ℂ) : ℂ := if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)

lemma re_div_two_I (w : ℂ) : (w / (2 * Complex.I)).re = w.im / 2 := by
  have e : w / (2 * Complex.I) = -(Complex.I * w) / 2 := by
    field_simp
    rw [sq, Complex.I_mul_I]
    ring
  rw [e]
  simp

/-- **`Re(Δ + τ v_*) > 0`** for the pairs `(z₁, z̄₂)` of the statement at times of the interval. -/
lemma re_den_pos {z₁ z₂ : ℂ} {η τ : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (h0 : η = 0 → z₁ = z₂ ∧ z₁.re ^ 2 < 4 ∧ 0 < τ) :
    0 < (specGap z₁ (conj z₂) + (τ : ℂ) * vStarPair (mscOf z₁) (mscLowOf z₂)).re := by
  unfold specGap vStarPair
  rw [Complex.add_re, re_div_two_I, Complex.re_ofReal_mul, re_div_two_I]
  rcases hη.lt_or_eq with hpos | hzero
  · have p₁ : 0 < z₁.im := h₁ ▸ hpos
    have p₂ : 0 < z₂.im := h₂ ▸ hpos
    have e₁ : mscOf z₁ = scStieltjes z₁ := ite_eq_left p₁
    have e₂ : mscLowOf z₂ = conj (scStieltjes z₂) := by
      rw [mscLowOf, ← QD.Lib.Semicircle.scStieltjes_conj]; exact ite_eq_left p₂
    rw [e₁, e₂, Complex.sub_im, Complex.sub_im, Complex.conj_im, Complex.conj_im, h₁, h₂]
    have := QD.Lib.PropagationShared.im_scStieltjes_pos' p₁
    have := QD.Lib.PropagationShared.im_scStieltjes_pos' p₂
    nlinarith
  · obtain ⟨rfl, hE, hτ0⟩ := h0 hzero.symm
    have p₁ : ¬ 0 < z₁.im := by rw [h₁, ← hzero]; exact lt_irrefl 0
    have e₁ : mscOf z₁ = mscBoundary z₁.re := ite_eq_right p₁
    have e₂ : mscLowOf z₁ = conj (mscBoundary z₁.re) := ite_eq_right p₁
    rw [e₁, e₂, Complex.sub_im, Complex.sub_im, Complex.conj_im, Complex.conj_im, mscBoundary_im]
    have hs : 0 < Real.sqrt (4 - z₁.re ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [h₁, ← hzero]
    nlinarith

/-- The walk kernel `K_s(m(z₁), m(z̄₂))` is continuous in the time (at `η = 0` for `z₁ = z₂`, `|E| ≤ 2` and `t < 1`). -/
lemma continuousAt_walkKernel_opp {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {z₁ z₂ : ℂ}
    {η : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 ≤ η) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : η = 0 → z₁ = z₂ ∧ z₁.re ^ 2 ≤ 4 ∧ t < 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (mscOf z₁) (mscLowOf z₂)) t := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  unfold walkKernel walkLambda
  rcases hη.lt_or_eq with hpos | hzero
  · have p₁ : 0 < z₁.im := h₁ ▸ hpos
    have p₂ : 0 < z₂.im := h₂ ▸ hpos
    have e₁ : mscOf z₁ = scStieltjes z₁ := ite_eq_left p₁
    have e₂ : mscLowOf z₂ = conj (scStieltjes z₂) := by
      rw [mscLowOf, ← QD.Lib.Semicircle.scStieltjes_conj]; exact ite_eq_left p₂
    obtain ⟨hm0₁, hm1₁⟩ := scStieltjes_mem p₁
    obtain ⟨hm0₂, hm1₂⟩ := scStieltjes_mem p₂
    rw [e₁, e₂]
    refine continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1
      (half_lt_norm_inv_sub (mul_ne_zero hm0₁ ((map_ne_zero _).2 hm0₂)) ?_))
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (scStieltjes z₁), norm_nonneg (scStieltjes z₂)]
  · obtain ⟨rfl, hE, ht⟩ := h0 hzero.symm
    have p₁ : ¬ 0 < z₁.im := by rw [h₁, ← hzero]; exact lt_irrefl 0
    have e₁ : mscOf z₁ = mscBoundary z₁.re := ite_eq_right p₁
    have e₂ : mscLowOf z₁ = conj (mscBoundary z₁.re) := ite_eq_right p₁
    have e : (mscBoundary z₁.re * conj (mscBoundary z₁.re))⁻¹ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mscBoundary hE]
      simp
    rw [e₁, e₂, e]
    exact continuousAt_walkKernel (isUnit_one_sub_walk hSB hB ht0 ht)

/-- **The opposite-sign distance of one pair passes to limits** along convergent times, trace fields and resolvents. -/
theorem distFromWalk_le_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒬 : Matrix Λ Λ ℂ) {ε : ℝ≥0∞} {z₁ z₂ : ℂ} {η : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 ≤ η)
    {tk : ℕ → ℝ} {t : ℝ} (ht : Tendsto tk atTop (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : η = 0 → z₁ = z₂ ∧ z₁.re ^ 2 < 4 ∧ t < 1) {g₁k g₂k : ℕ → Λ → ℂ} {g₁ g₂ : Λ → ℂ}
    (hg₁ : Tendsto g₁k atTop (𝓝 g₁)) (hg₂ : Tendsto g₂k atTop (𝓝 g₂))
    {G₁k G₂k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₁ : Tendsto G₁k atTop (𝓝 G₁)) (hG₂ : Tendsto G₂k atTop (𝓝 G₂))
    (h : ∀ k, distFromWalk (walkMatrix c Λ) 𝒬 (tk k) z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (g₁k k)
      (fun x => conj (g₂k k x)) (twoRes (G₁k k) (G₂k k)ᴴ) ≤ ε) :
    distFromWalk (walkMatrix c Λ) 𝒬 t z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) g₁ (fun x => conj (g₂ x))
      (twoRes G₁ G₂ᴴ) ≤ ε := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have hτ : Tendsto (fun k => 1 - tk k) atTop (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hden := re_den_pos (τ := 1 - t) h₁ h₂ hη (by linarith) fun hz =>
    ⟨(h0 hz).1, (h0 hz).2.1, by linarith [(h0 hz).2.2]⟩
  have hden' : specGap z₁ (conj z₂) + ((1 - t : ℝ) : ℂ) * vStarPair (mscOf z₁) (mscLowOf z₂) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hden
    exact lt_irrefl 0 hden
  have hK := (continuousAt_walkKernel_opp (Λ := Λ) hc hdeg h₁ h₂ hη ht0 ht1 fun hz =>
    ⟨(h0 hz).1, (h0 hz).2.1.le, (h0 hz).2.2⟩).tendsto.comp ht
  have hv : Tendsto (fun k => traceGap (g₁k k) fun x => conj (g₂k k x)) atTop
      (𝓝 (traceGap g₁ fun x => conj (g₂ x))) := by
    unfold traceGap
    refine tendsto_pi_nhds.2 fun x => ?_
    refine Tendsto.div_const (Tendsto.sub ((continuous_apply x).tendsto _ |>.comp hg₁) ?_) _
    exact (Complex.continuous_conj.tendsto _).comp ((continuous_apply x).tendsto _ |>.comp hg₂)
  have hX := ((continuous_twoRes₂ (Λ := Λ) (M := M)).tendsto _).comp (hG₁.prodMk_nhds
    ((continuous_id.matrix_conjTranspose.tendsto _).comp hG₂))
  exact distOpp_le_of_tendsto hSB hB 𝒬 hτ (by linarith) hden' hv hX hK h

/-- **The opposite-sign distances pass to limits** (one parameter at `η = 0`, `|E| < 2`). -/
lemma limitClosed_distOpp {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {U : List ℂ}
    {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ} (𝒬 : Matrix Λ Λ ℂ) (ε : ℝ≥0∞) (hη : 0 ≤ η)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 < 4) (hU1 : η = 0 → ∀ z₁ ∈ U, ∀ z₂ ∈ U, z₁ = z₂) (hsJ : 0 ≤ sJ)
    (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H _ g _ => ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      distFromWalk (walkMatrix c Λ) 𝒬 t z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (g z₁) (fun x => conj (g z₂ x))
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ (g z₁))
          (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂))ᴴ) ≤ ε := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ h1 h2 hconv _ _ _ _ _ hQ z₁ hz₁ z₂ hz₂
  exact distFromWalk_le_of_tendsto hc hdeg 𝒬 (hU z₁ hz₁).1 (hU z₂ hz₂).1 hη ht (hsJ.trans h1) (h2.trans hsF)
    (fun h0 => ⟨hU1 h0 z₁ hz₁ z₂ hz₂, (hU z₁ hz₁).2, h2.trans_lt (hsF1 h0)⟩) (hconv z₁ hz₁).1 (hconv z₂ hz₂).1
    (hconv z₁ hz₁).2.2.1 (hconv z₂ hz₂).2.2.1 fun k => hQ k z₁ hz₁ z₂ hz₂

end QD.Propagation
