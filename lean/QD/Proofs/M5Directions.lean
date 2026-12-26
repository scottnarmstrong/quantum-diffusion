module

public import QD.Statements.M5.M5Directions
public import QD.Statements.M5.M5Triples
public import QD.Statements.M5.M5Deletion
public import QD.Statements.M2.M2NetsClaim
public import QD.Statements.M5.M5BallClaim
public import QD.Statements.Background.CauchyInterlacing
public import QD.Proofs.M5Directions.SiteStep
public import QD.Proofs.M5Directions.Pair
public import QD.Lib.ImaginaryTools

/-!
# Proposition 9.2: from a count to all directions

Lemma 9.10 on each prescribed region (its exceptional probability is kept for the
final sum); on the triples, Steps 1-5 give the norm bounds outside an event of probability `exp(KM - Mb)` (`site_step'`,
`pair_step'`). For small `b`, or `b < |Ω|`, the right sides are at least one.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace QD.M5Directions

/-- A triple violating `TripleCount` is a triple of Lemma 9.10. -/
lemma eigDesc_lt_of_not_count {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {z : ℂ} {b : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset Λ} (hA : A.card = 3) (h : ¬ TripleCount z b H A) :
    eigDesc (compress (matImPart (matResolvent H z)) (orbitalsOf M A)) ⌈(9 / 4 : ℝ) * M⌉₊ < Real.exp (-(100 * b)) := by
  by_contra hc
  push Not at hc
  refine h (le_count_of_le_eigDesc ((QD.Lib.ImaginaryTools.isHermitian_matImPart _).submatrix _) ?_ hc)
  rw [Fintype.card_coe, orbitalsOf, Finset.card_product, hA, Finset.card_univ, Fintype.card_fin]
  have : (9 / 4 : ℝ) * M ≤ ((3 * M : ℕ) : ℝ) := by push_cast; nlinarith
  exact Nat.ceil_le.2 this

/-- The events of Lemma 9.10 and of the steps cover the event. -/
lemma split_triples {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {z : ℂ} {b b₀ : ℝ} (Ω : Finset Λ) (P : _ → Prop) :
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | M5.HasCount Ω b₀ (matResolvent H z) ∧ P H} ⊆
      {H | M5.HasCount Ω b₀ (matResolvent H z) ∧ ∃ A : Finset Λ, A ⊆ Ω ∧ A.card = 3 ∧
          eigDesc (compress (matImPart (matResolvent H z)) (orbitalsOf M A)) ⌈(9 / 4 : ℝ) * M⌉₊ <
            Real.exp (-(100 * b))} ∪
        {H | (∀ A ⊆ Ω, A.card = 3 → TripleCount z b H A) ∧ P H} := by
  intro H ⟨hc, hP⟩
  by_cases h : ∀ A ⊆ Ω, A.card = 3 → TripleCount z b H A
  · exact Or.inr ⟨h, hP⟩
  · push Not at h
    obtain ⟨A, hA, h3, hA'⟩ := h
    exact Or.inl ⟨hc, A, hA, h3, eigDesc_lt_of_not_count h3 hA'⟩

/-- Two exceptional probabilities below `exp(c - 1)` sum to at most `exp c`. -/
lemma two_exp_le {a₁ a₂ c : ℝ} (h₁ : a₁ ≤ c - 1) (h₂ : a₂ ≤ c - 1) :
    ENNReal.ofReal (Real.exp a₁) + ENNReal.ofReal (Real.exp a₂) ≤ ENNReal.ofReal (Real.exp c) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := Real.exp_le_exp.2 h₁
  have e2 := Real.exp_le_exp.2 h₂
  have : Real.exp (c - 1) * 2 ≤ Real.exp c := by
    rw [Real.exp_sub]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_pos c]
  linarith

/-- An outer measure of a probability measure is at most a right side `≥ 1`. -/
lemma le_of_one_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (S : Set X) {c : ℝ}
    (hc : 0 ≤ c) : μ S ≤ ENNReal.ofReal (Real.exp c) :=
  prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hc))

lemma card_pos_of_region {Λ : Finset (Fin 3 → ℤ)} {x : Fin 3 → ℤ} {Ω : Finset (Fin 3 → ℤ)} (h : M5.IsLocalRegion Λ x Ω) :
    (1 : ℝ) ≤ Ω.card := by
  have hx : x ∈ Ω := h.2.2.1 x h.1 (by simp [Site.norm1])
  exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩

/-- **Proposition 9.2.** -/
theorem proof : QD.M5Deletion.Stmt → QD.M5Triples.Stmt → QD.M2NetsClaim.Stmt → QD.M5BallClaim.Stmt →
    QD.CauchyInterlacing.Stmt → QD.M5Directions.Stmt := by
  intro hD hT hN hB hI cg Cg Cz hcg hcgCg
  obtain ⟨CT, hCT, MT, hTr⟩ := hT cg Cg Cz hcg hcgCg
  obtain ⟨K₁, b₁, M₁, hS⟩ := site_step' hD hN hB hI cg Cg Cz hcg hcgCg
  obtain ⟨K₂, b₂, M₂, hP⟩ := pair_step' hD hN hB hI cg Cg Cz hcg
  set C := CT + |K₁| + |K₂| + |b₁| + |b₂| + 3 with hC
  refine ⟨C, by positivity, max (max MT (max M₁ M₂)) 1, fun M hM n Λ hΛ μ hμ z hz hzC b₀ b hb₀ hb => ?_⟩
  have hMT : MT ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM₁ : M₁ ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM
  have hM₂ : M₂ ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have := isProb_of_law' hμ
  have hb0 : 0 ≤ b := by linarith
  have hCa : |K₁| + |b₁| + 1 ≤ C - CT - 2 := by
    rw [hC]; linarith [abs_nonneg K₂, abs_nonneg b₂]
  have hCb : |K₂| + |b₂| + 1 ≤ C - CT - 2 := by
    rw [hC]; linarith [abs_nonneg K₁, abs_nonneg b₁]
  refine ⟨fun x Ωx hΩx => ⟨ae_isUnit' hμ hz x, ?_⟩, fun x y Ωx Ωy hxy hΩx hΩy => ?_⟩
  · have hΩ1 := card_pos_of_region hΩx
    set k : ℝ := M * Ωx.card with hk
    have hkM : (M : ℝ) ≤ k := by rw [hk]; nlinarith
    by_cases hsmall : b < b₁ ∨ b < Ωx.card
    · refine le_of_one_le _ ?_
      rcases hsmall with h | h
      · have : b ≤ |b₁| := (le_abs_self _).trans' h.le
        have : C ≥ |b₁| := by rw [hC]; linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg b₂]
        nlinarith
      · nlinarith
    push Not at hsmall
    refine (measure_mono (split_triples (b := b) (b₀ := b₀) _ _)).trans ((measure_union_le _ _).trans ?_)
    have hk1 : 1 ≤ k := hMr.trans hkM
    have hCk : (CT + |K₁| + 1) * k ≤ C * k := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b₁]) (by linarith)
    have hK : K₁ * M ≤ |K₁| * k := by nlinarith [le_abs_self K₁, abs_nonneg K₁]
    refine (add_le_add (hTr M hMT n Λ hΛ μ hμ z hz hzC x.1 Ωx hΩx b₀ b hb₀ hb hsmall.2)
      (hS M hM₁ n Λ hΛ μ hμ z hz hzC b hsmall.1 x Ωx hΩx hsmall.2)).trans (two_exp_le ?_ ?_)
    · nlinarith [abs_nonneg K₁]
    · nlinarith [abs_nonneg K₁]
  · have hΩ1 := card_pos_of_region hΩx
    have hΩ2 := card_pos_of_region hΩy
    set k : ℝ := M * Ωx.card + M * Ωy.card with hk
    have hkM : (M : ℝ) ≤ k := by rw [hk]; nlinarith
    have hk1 : 1 ≤ k := hMr.trans hkM
    by_cases hsmall : b < b₂ ∨ b < Ωx.card ∨ b < Ωy.card
    · refine le_of_one_le _ ?_
      rcases hsmall with h | h | h
      · have : b ≤ |b₂| := (le_abs_self _).trans' h.le
        have : C ≥ |b₂| := by rw [hC]; linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg b₁]
        nlinarith
      · nlinarith
      · nlinarith
    push Not at hsmall
    obtain ⟨hb₂, hbx, hby⟩ := hsmall
    have e1 := split_triples (M := M) (z := z) (b := b) (b₀ := b₀) (Ωx.subtype (· ∈ Λ)) fun H =>
      M5.HasCount (Ωy.subtype (· ∈ Λ)) b₀ (matResolvent H z) ∧ Real.exp (500 * b) < matOpNorm (block (matResolvent H z) x y)
    have e2 := split_triples (M := M) (z := z) (b := b) (b₀ := b₀) (Ωy.subtype (· ∈ Λ)) fun H =>
      (∀ A ⊆ Ωx.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
        Real.exp (500 * b) < matOpNorm (block (matResolvent H z) x y)
    have hB2 : μ {H | (∀ A ⊆ Ωy.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
        (∀ A ⊆ Ωx.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
        Real.exp (500 * b) < matOpNorm (block (matResolvent H z) x y)} ≤
        ENNReal.ofReal (Real.exp (K₂ * M - M * b)) :=
by
      refine le_trans (measure_mono ?_) (hP M hM₂ n Λ hΛ μ hμ z hz hzC b hb₂ x y Ωx Ωy hxy hΩx hΩy)
      intro H hH
      exact ⟨hH.2.1, hH.1, hH.2.2⟩
    refine (measure_mono e1).trans ((measure_union_le _ _).trans ((add_le_add
      (hTr M hMT n Λ hΛ μ hμ z hz hzC x.1 Ωx hΩx b₀ b hb₀ hb hbx) (le_trans (measure_mono fun H hH =>
        e2 ⟨hH.2.1, hH.1, hH.2.2⟩) ((measure_union_le _ _).trans (add_le_add
        (hTr M hMT n Λ hΛ μ hμ z hz hzC y.1 Ωy hΩy b₀ b hb₀ hb hby) hB2)))).trans ?_))
    have hCk : (CT + |K₂| + 3) * k ≤ C * k := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b₂]) (by linarith)
    have hK : K₂ * M ≤ |K₂| * k := by nlinarith [le_abs_self K₂, abs_nonneg K₂]
    have hx' : CT * (M * Ωx.card) ≤ CT * k := mul_le_mul_of_nonneg_left (by rw [hk]; nlinarith) hCT.le
    have hy' : CT * (M * Ωy.card) ≤ CT * k := mul_le_mul_of_nonneg_left (by rw [hk]; nlinarith) hCT.le
    refine (add_le_add le_rfl (two_exp_le (c := C * k - M * b / 8 - 1) ?_ ?_)).trans (two_exp_le ?_ (by linarith))
    all_goals
      have h0 : 0 ≤ k := by linarith only [hk1]
      have h1 : 0 ≤ |K₂| * k := mul_nonneg (abs_nonneg K₂) h0
      have h2 : 0 ≤ CT * k := mul_nonneg hCT.le h0
      have h3 : 0 ≤ (M : ℝ) * b := mul_nonneg (by linarith only [hMr]) hb0
      linarith only [h0, h1, h2, h3, hCk, hK, hx', hy', hk1]

end QD.M5Directions
