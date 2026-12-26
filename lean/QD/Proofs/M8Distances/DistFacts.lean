module

public import QD.Proofs.M8Distances.ChainNear
public import QD.Proofs.M8Distances.MeshCont
public import QD.Proofs.M8Distances.LeftGood
public import QD.Proofs.M8Distances.Step3Data

/-!
# Lemma 13.8, the strict-bounds step: sizes of the continued data near the reference (proof of Lemma 13.8)

For the last link of the distance chain (`mesh_last_step`) the continued data need norms `≤ b`, and the continuations must exist.
A datum `(v, X)` within `ρ ≤ R₀` of the reference at time `s` gives, by (A)/(B) of Proposition 5.9, at every `s' ∈ [s, 1]`: the
continuation exists and `‖cont_{s'-s}X‖ ≤ (1 + Cρ)/η` (the reference continues to itself, `‖K_{s'}‖ ≤ (1 - s' + η)⁻¹`):
`opp_cont_facts`, `same_cont_facts`. The trace part: `‖diag(v - v_*)𝒬‖ ≤ ρ` and `‖T_τ‖ ≤ 1 + ρ/η` (`diag_le_of_distOpp`,
`norm_transformT_real_le`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- The first term of a distance. -/
lemma diag_le_of_distOpp {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {τ : ℝ}
    {Δ vs : ℂ} {v v' : n → ℂ} {X X' : Matrix n n ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal ρ) :
    ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ ≤ ρ := by
  have h : ENNReal.ofReal (matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬)) ≤ ENNReal.ofReal ρ := by
    refine le_trans ?_ hd
    unfold distOpp
    exact le_self_add.trans le_self_add
  exact (ENNReal.ofReal_le_ofReal_iff hρ).1 h

/-- The second term of a distance. -/
lemma sub_le_of_distOpp {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {τ : ℝ}
    {Δ vs : ℂ} {v v' : n → ℂ} {X X' : Matrix n n ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal ρ) : (τ + ‖Δ‖) * ‖X - X'‖ ≤ ρ := by
  have h : ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - X')) ≤ ENNReal.ofReal ρ := by
    refine le_trans ?_ hd
    unfold distOpp
    exact le_add_self.trans le_self_add
  exact (ENNReal.ofReal_le_ofReal_iff hρ).1 h

/-- The transform at a real pair `Δ = η > 0`, `v_* = w ≥ 0`, horizon `τ ∈ [0, 1]`. -/
lemma norm_transformT_real_le {n : Type*} [Fintype n] [DecidableEq n] (𝒬 : Matrix n n ℂ) {τ η w ρ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hη : 0 < η) (hw : 0 ≤ w) {v : n → ℂ} (hv : ‖Matrix.diagonal (fun x => v x - (w : ℂ)) * 𝒬‖ ≤ ρ) :
    ‖transformT 𝒬 τ (η : ℂ) (w : ℂ) v‖ ≤ 1 + ρ / η := by
  have hden : 0 < η + τ * w := by positivity
  have hk : ‖((τ : ℂ) / ((η : ℂ) + τ * w))‖ ≤ η⁻¹ := by
    rw [show ((η : ℂ) + τ * w) = ((η + τ * w : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hτ hden.le), div_le_iff₀ hden]
    rw [inv_mul_eq_div, le_div_iff₀ hη]
    nlinarith [mul_nonneg hτ hw, mul_nonneg (mul_nonneg hτ hw) (sub_nonneg.2 hτ1)]
  unfold transformT
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    by_cases hn : IsEmpty n
    · have e : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
      rw [e, norm_zero]
      norm_num
    · have : Nonempty n := not_isEmpty_iff.1 hn
      rw [Matrix.cstar_norm_def, map_one, norm_one]
  have h2 : ‖((τ : ℂ) / ((η : ℂ) + τ * w))‖ * ‖Matrix.diagonal (fun x => v x - (w : ℂ)) * 𝒬‖ ≤ η⁻¹ * ρ :=
    mul_le_mul hk hv (norm_nonneg _) (inv_nonneg.2 hη.le)
  have e : ρ / η = η⁻¹ * ρ := div_eq_inv_mul _ _
  linarith

/-- `‖K_s(z, z̄)‖ ≤ (1 - s + η)⁻¹` at an upper parameter `z` with `|Re z| < 2`, `Im z ≤ 1`. -/
lemma norm_refOpp_le {Λ : Finset (Fin 3 → ℤ)} {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hre : |z.re| < 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes (conj z))‖ ≤ (1 - s + z.im)⁻¹ := by
  have hpos : 0 < 1 - s + z.im := by linarith
  have h := norm_walkKernel_conj_le (Λ := Λ) hc hdeg hre le_rfl hz hz1 hs0 hpos
  simp only [Complex.eta] at h
  rwa [QD.Lib.HeightLength.heightLength_sq hpos] at h

/-- `‖K_s(z, z)‖ ≤ (1 - s + η)⁻¹` at an upper parameter `z` with `|Re z| < 2`, `Im z ≤ 1`. -/
lemma norm_refSame_le {Λ : Finset (Fin 3 → ℤ)} {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hre : |z.re| < 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)‖ ≤ (1 - s + z.im)⁻¹ := by
  have hpos : 0 < 1 - s + z.im := by linarith
  obtain ⟨-, h1, him⟩ := QD.Lib.ContinuationInverses.msc_facts (E := z.re) hre le_rfl hz.le hz1
    (m := scStieltjes ⟨z.re, z.im⟩)
    (by simp [hz])
  simp only [Complex.eta] at h1 him
  have hm0 : scStieltjes z ≠ 0 := fun h0 => by
    have : 0 < √((4 - |z.re| ^ 2) / 64) := Real.sqrt_pos.2 (by nlinarith [abs_nonneg z.re])
    rw [h0, Complex.zero_im] at him
    linarith
  exact QD.Lib.ContinuationInverses.norm_walkKernel_le (QD.Lib.Moment.norm_cplx_walkMatrix_le hc hdeg) hs0 hpos hz.le
    h1 h1 hm0 hm0

/-- From `(τ + η)‖Y - K‖ ≤ d` and `‖K‖ ≤ (τ + η)⁻¹`: `‖Y‖ ≤ (1 + d)/η`. -/
lemma norm_le_of_near {n : Type*} [Fintype n] [DecidableEq n] {Y K : Matrix n n ℂ} {τ η d : ℝ} (hτ : 0 ≤ τ)
    (hη : 0 < η) (hd : (τ + η) * ‖Y - K‖ ≤ d) (hK : ‖K‖ ≤ (τ + η)⁻¹) : ‖Y‖ ≤ (1 + d) / η := by
  have hp : 0 < τ + η := by linarith
  have h1 : ‖Y - K‖ ≤ d / (τ + η) := by rw [le_div_iff₀ hp, mul_comm]; exact hd
  have h2 := norm_add_le (Y - K) K
  rw [sub_add_cancel] at h2
  have h3 : ‖Y‖ ≤ (1 + d) / (τ + η) := by
    rw [add_div, one_div]
    linarith
  have hd0 : 0 ≤ 1 + d := by
    have := mul_nonneg hp.le (norm_nonneg (Y - K))
    linarith
  exact h3.trans (div_le_div_of_nonneg_left hd0 hη (by linarith))

/-- **Continued conjugate-pair data near the reference.** -/
lemma opp_cont_facts (hC : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₂ C₂ : ℝ, 0 < R₂ ∧ 0 < C₂ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (s s' ρ : ℝ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 ≤ ρ → ρ ≤ R₂ →
      WardPair (walkMatrix c Λ) (1 - s) (specGap z (conj z)) v X →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) v X
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal ρ →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ))) ∧
      ‖continuation (walkMatrix c Λ) (s' - s) X‖ ≤ (1 + C₂ * ρ) / z.im := by
  obtain ⟨R₂, C₂, hR₂, hC₂, hA⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₂, C₂, hR₂, hC₂, fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 s s' ρ v X hs0 hss hs1 hρ0 hρ hW hd => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hre : |z.re| < 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨-, hcont, hWref⟩ := refOpp_facts (Λ := Λ) hc' hdeg hη hη1 hre
  have hopp := (hA Λ hΛ c hc hdeg 𝒢).1 z.re z.re z.im hz hz hη.le hη1
  simp only [Complex.eta, mk_conj, hη, ↓reduceIte] at hopp
  obtain ⟨hA', -⟩ := hopp
  have hgap : ‖specGap z (conj z)‖ = z.im := by
    rw [specGap_conj_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hfac := hA' s s' hs0 hss hs1 (by rw [hgap]; linarith)
  have hdR := hd.trans (ENNReal.ofReal_le_ofReal hρ)
  refine ⟨hfac.1 v X hW hdR, ?_⟩
  have hself := QD.Lib.distOpp_self (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z (conj z))
    (vStarPair (scStieltjes z) (scStieltjes (conj z))) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
    (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes (conj z)))
  have hLip := hfac.2 v (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z))) X _ hW
    (hWref s hs0 (hss.trans hs1)) hdR (by rw [hself]; exact zero_le)
  rw [hcont s s' hs0 hss hs1] at hLip
  have h2 := hLip.trans (ofReal_mul_le_of_le hC₂.le hd le_rfl)
  have h3 := sub_le_of_distOpp (mul_nonneg hC₂.le hρ0) h2
  rw [hgap] at h3
  exact norm_le_of_near (by linarith) hη h3 (norm_refOpp_le hc' hdeg hη hη1 hre (hs0.trans hss) hs1)

/-- **Continued repeated-pair data near the reference.** -/
lemma same_cont_facts (hC : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₂ C₂ : ℝ, 0 < R₂ ∧ 0 < C₂ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (s s' ρ : ℝ) (X : Matrix Λ Λ ℂ), 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 ≤ ρ → ρ ≤ R₂ →
      distSame (1 - s) z.im X (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) ≤ ρ →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ))) ∧
      ‖continuation (walkMatrix c Λ) (s' - s) X‖ ≤ (1 + C₂ * ρ) / z.im := by
  obtain ⟨R₂, C₂, hR₂, hC₂, hB⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₂, C₂, hR₂, hC₂, fun Λ hΛ c hc hdeg z hz hη hη1 s s' ρ X hs0 hss hs1 hρ0 hρ hd => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hre : |z.re| < 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨-, hcont⟩ := refSame_facts (Λ := Λ) hc' hdeg hη
  have hsame := (hB Λ hΛ c hc hdeg ⊥).2 z.re z.re z.im hz hz hη.le hη1 true
  simp only [Complex.eta, hη, ↓reduceIte] at hsame
  obtain ⟨hB', -⟩ := hsame
  have hfac := hB' s s' hs0 hss hs1 (by linarith)
  have hdR := hd.trans hρ
  refine ⟨hfac.1 X hdR, ?_⟩
  have hself : distSame (1 - s) z.im (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z))
      (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) = 0 := by
    simp only [distSame, sub_self]
    exact mul_eq_zero_of_right _ (norm_zero (E := Matrix Λ Λ ℂ))
  have hLip := hfac.2 X _ hdR (by rw [hself]; exact hR₂.le)
  rw [hcont s s' hs0 hss hs1] at hLip
  have hratio : ((1 - s') + z.im) / ((1 - s) + z.im) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hr0 : 0 ≤ ((1 - s') + z.im) / ((1 - s) + z.im) := div_nonneg (by linarith) (by linarith)
  have h3 : (1 - s' + z.im) * ‖continuation (walkMatrix c Λ) (s' - s) X -
      walkKernel (walkMatrix c Λ) s' (scStieltjes z) (scStieltjes z)‖ ≤ C₂ * ρ := by
    have e : distSame (1 - s') z.im (continuation (walkMatrix c Λ) (s' - s) X)
        (walkKernel (walkMatrix c Λ) s' (scStieltjes z) (scStieltjes z)) = (1 - s' + z.im) *
          ‖continuation (walkMatrix c Λ) (s' - s) X -
            walkKernel (walkMatrix c Λ) s' (scStieltjes z) (scStieltjes z)‖ := rfl
    rw [← e]
    have hd0 : 0 ≤ distSame (1 - s) z.im X (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) :=
      mul_nonneg (by linarith) (norm_nonneg _)
    calc _ ≤ C₂ * (((1 - s') + z.im) / ((1 - s) + z.im)) *
          distSame (1 - s) z.im X (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) := hLip
      _ ≤ C₂ * 1 * ρ := by gcongr
      _ = C₂ * ρ := by ring
  exact norm_le_of_near (by linarith) hη h3 (norm_refSame_le hc' hdeg hη hη1 hre (hs0.trans hss) hs1)

end QD.M8Distances
