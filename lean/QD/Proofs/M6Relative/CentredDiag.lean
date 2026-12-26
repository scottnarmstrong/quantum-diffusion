module

public import QD.Proofs.M6Relative.Assemble
public import QD.Proofs.M6Relative.Start
public import QD.Statements.M1.M1FloorClaim
public import QD.Lib.RelNorm
public import QD.Lib.RelNormForms
public import QD.Lib.MatrixBasics
public import QD.Lib.HeightLength
public import QD.Lib.Walk
public import QD.Lib.ContinuationInverses
public import QD.Lib.VStarConj

/-!
# Lemma 10.7, Step 5: from `C°` to `C`

"The diagonal subtracted in (10.27) changes in relative norm by at most `C‖δ Im g‖_∞`, by the second bound in
(5.29)." The distance reads `C_τ` while the probabilistic steps bound `C°_τ = C_τ - α_τ diag(T_τᵗ𝟙)`. On the singleton
grid the two diagonals differ by `α_τ κ_τ diag(v - v')` with `κ_τ = τ/(η + τv_*)`; the floor `ℰ_{τ,η} ⪰ ηh² = η/(τ + η)` of
`M1FloorClaim` bounds its relative norm by `C‖v - v'‖_∞` (`C = c₀⁻²`, `Im m ≥ c₀`). This is proved directly (no Ward identity
is
needed): Lemma 5.8 would ask for `WardPair` of both data. At `η = 0` the diagonal vanishes (`α_τ = 0`), and at `τ = 0`
(`s = 1`, `η > 0`) both `T` are the identity.

`Part.imp_live` is the deterministic weakening of `Part.imp` that may read the setting (cube, conductances, energy, `η`, and
`s ≤ 1`, `η = 0 → s < 1`, `s_a ≤ s` from the live path). `part_centred_of_circ`: the trace part and the `C°` part give the
relative-norm part of the distance.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.VStarConj

section Diag

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A floor `Φ ⪰ c > 0` bounds the relative norm of a diagonal matrix by its entries over `c`. -/
lemma relNorm_diagonal_le_of_floor {Φ : Matrix n n ℂ} {c d : ℝ} (hc : 0 < c)
    (hΦ : (Φ - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) {e : n → ℂ} (hd : 0 ≤ d) (he : ∀ i, ‖e i‖ ≤ d) :
    relNorm Φ (Matrix.diagonal e) ≤ ENNReal.ofReal (d / c) := by
  have hlen : ∀ f : n → ℂ, √c * √(∑ i, ‖f i‖ ^ 2) ≤ Lib.RelNormForms.formLen Φ f := by
    intro f
    have h0 := hΦ.re_dotProduct_nonneg f
    have e1 : star f ⬝ᵥ ((Φ - (c : ℂ) • (1 : Matrix n n ℂ)) *ᵥ f) =
        star f ⬝ᵥ (Φ *ᵥ f) - (c : ℂ) * (star f ⬝ᵥ f) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e1, Lib.MatrixBasics.star_dotProduct_self, RCLike.re_to_complex, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h0
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (by linarith)
  refine Lib.RelNormForms.relNorm_le_of_norm_form_le (div_nonneg hd hc.le) fun f w => ?_
  have h1 : ‖star f ⬝ᵥ (Matrix.diagonal e *ᵥ w)‖ ≤ d * ∑ i, ‖f i‖ * ‖w i‖ := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_mul, norm_star]
    calc ‖f i‖ * (‖e i‖ * ‖w i‖) = ‖e i‖ * (‖f i‖ * ‖w i‖) := by ring
      _ ≤ d * (‖f i‖ * ‖w i‖) := mul_le_mul_of_nonneg_right (he i) (by positivity)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖w i‖)
  have hsc : √c * √c = c := Real.mul_self_sqrt hc.le
  set A := √(∑ i, ‖f i‖ ^ 2)
  set B := √(∑ i, ‖w i‖ ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  calc ‖star f ⬝ᵥ (Matrix.diagonal e *ᵥ w)‖ ≤ d * (A * B) := h1.trans (mul_le_mul_of_nonneg_left h2 hd)
    _ = d / c * ((√c * A) * (√c * B)) := by
        rw [show (√c * A) * (√c * B) = (√c * √c) * (A * B) by ring, hsc]
        field_simp
    _ ≤ d / c * (Lib.RelNormForms.formLen Φ f * Lib.RelNormForms.formLen Φ w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hlen f) (hlen w) (by positivity)
          (Lib.RelNormForms.formLen_nonneg _ _)) (div_nonneg hd hc.le)
    _ = d / c * Lib.RelNormForms.formLen Φ f * Lib.RelNormForms.formLen Φ w := by ring

omit [DecidableEq n] in
/-- Over an empty index type every relative norm vanishes. -/
lemma relNorm_le_of_isEmpty [IsEmpty n] (Φ Y : Matrix n n ℂ) (x : ℝ≥0∞) : relNorm Φ Y ≤ x := by
  refine (Lib.RelNormForms.relNorm_le_of_norm_form_le le_rfl fun f w => ?_).trans (by simp)
  simp [dotProduct]

/-- `C_τ` and `C°_τ` differ by the diagonal `α_τ diag(Tᵗ𝟙)`. -/
lemma centredC_sub_eq (S : Matrix n n ℝ) (τ : ℝ) (Δ vS : ℂ) (X X' T T' : Matrix n n ℂ) :
    centredC S τ X T - centredC S τ X' T' = (centredCirc S τ Δ vS X T - centredCirc S τ Δ vS X' T') +
      Matrix.diagonal (alphaTau τ Δ vS • (Tᵀ *ᵥ (fun _ => 1) - T'ᵀ *ᵥ (fun _ => 1))) := by
  have e : Matrix.diagonal (Tᵀ *ᵥ (fun _ => 1) - T'ᵀ *ᵥ (fun _ => 1)) =
      Matrix.diagonal (Tᵀ *ᵥ (fun _ => (1 : ℂ))) - Matrix.diagonal (T'ᵀ *ᵥ (fun _ => 1)) := (Matrix.diagonal_sub _ _).symm
  unfold centredCirc
  rw [Matrix.diagonal_smul, e, smul_sub]
  abel

/-- On the identity grid the column sums of two transforms differ by `κ_τ (v - v')`. -/
lemma transformT_one_sums (τ : ℝ) (Δ vS : ℂ) (v v' : n → ℂ) :
    (transformT 1 τ Δ vS v)ᵀ *ᵥ (fun _ => 1) - (transformT 1 τ Δ vS v')ᵀ *ᵥ (fun _ => 1) =
      ((τ : ℂ) / (Δ + τ * vS)) • (v - v') := by
  funext i
  simp only [transformT, Matrix.mul_one, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.diagonal_transpose, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  ring

/-- **The diagonal difference** (second bound of (5.29) on the singleton grid): with the floor
`ℰ_{τ,η} ⪰ ηh²` and `v_* = c ≥ c₀`, the relative norm of `α_τ diag(T(v)ᵗ𝟙 - T(v')ᵗ𝟙)` is at most `‖diag(v - v')‖/c₀²`. -/
lemma relNorm_centredDiag_le {S : Matrix n n ℝ} {τ η c₀ c : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hτη : 0 < τ + η)
    (hfl : (energyForm S τ η - ((η * heightLength τ η ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hc : c₀ ≤ c) (v v' : n → ℂ) :
    relNorm (energyForm S τ η) (Matrix.diagonal (alphaTau τ (η : ℂ) (c : ℂ) •
      ((transformT 1 τ (η : ℂ) (c : ℂ) v)ᵀ *ᵥ (fun _ => 1) - (transformT 1 τ (η : ℂ) (c : ℂ) v')ᵀ *ᵥ (fun _ => 1)))) ≤
      ENNReal.ofReal (‖Matrix.diagonal (v - v')‖ / c₀ ^ 2) := by
  rw [transformT_one_sums, smul_smul]
  have hc0 : 0 < c := hc₀.trans_le hc
  have k1 : c₀ * (τ + η) ≤ η + τ * c := by
    nlinarith [mul_le_mul_of_nonneg_left hc hτ, mul_le_mul_of_nonneg_right hc₁ hη]
  have hden : 0 < η + τ * c := lt_of_lt_of_le (mul_pos hc₀ hτη) k1
  set r : ℝ := η * τ / (η + τ * c) ^ 2 with hr
  have er : alphaTau τ (η : ℂ) (c : ℂ) * ((τ : ℂ) / ((η : ℂ) + τ * c)) = (r : ℂ) := by
    have h0 : ((η : ℂ) + τ * c) ≠ 0 := by exact_mod_cast hden.ne'
    unfold alphaTau
    rw [hr]
    push_cast
    field_simp
  rw [er]
  have hD : 0 ≤ ‖Matrix.diagonal (v - v')‖ := norm_nonneg _
  rcases hη.eq_or_lt with h0 | hpos
  · -- `η = 0`: the diagonal vanishes
    have : r = 0 := by rw [hr, ← h0]; simp
    rw [this, Complex.ofReal_zero, zero_smul, Matrix.diagonal_zero']
    refine (Lib.RelNormForms.relNorm_le_of_norm_form_le le_rfl fun f w => ?_).trans
      (ENNReal.ofReal_le_ofReal (by positivity))
    simp
  · have hr0 : 0 ≤ r := by positivity
    have hh := QD.Lib.HeightLength.heightLength_sq hτη
    set cf : ℝ := η * heightLength τ η ^ 2 with hcf
    have hcf' : cf = η / (τ + η) := by rw [hcf, hh, div_eq_mul_inv]
    have hcf0 : 0 < cf := by rw [hcf']; positivity
    refine (relNorm_diagonal_le_of_floor hcf0 hfl (mul_nonneg hr0 hD) fun i => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      refine mul_le_mul_of_nonneg_left ?_ hr0
      have := Lib.Walk.norm_entry_le_norm (Matrix.diagonal (v - v')) i i
      rwa [Matrix.diagonal_apply_eq] at this
    · -- `r (τ + η)/η ≤ c₀⁻²`
      rw [hcf', div_div_eq_mul_div, div_le_div_iff₀ hpos (by positivity)]
      have k2 : (c₀ * (τ + η)) ^ 2 ≤ (η + τ * c) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      have k3 : r * (η + τ * c) ^ 2 = η * τ := by
        rw [hr]
        field_simp
      have k4 : r * (c₀ * (τ + η)) ^ 2 ≤ η * τ := k3 ▸ mul_le_mul_of_nonneg_left k2 hr0
      have k5 : r * c₀ ^ 2 * (τ + η) ≤ η := by
        have : r * c₀ ^ 2 * (τ + η) * (τ + η) ≤ η * (τ + η) := by nlinarith
        exact le_of_mul_le_mul_right this hτη
      nlinarith [mul_le_mul_of_nonneg_left k5 hD]

end Diag

/-- **Deterministic weakening on the live path**: like `Part.imp`, the implication may read the setting and the times. -/
theorem Part.imp_live {Q₁ Q₂ : Clause}
    (h : ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∃ K : ℝ, 1 ≤ K ∧
      ∀ (M n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) →
      (∀ x, cd.degree x ≤ 1 / 2) → ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
      ∀ (Cq : ℝ) (s sa : ℝ≥0) (vs : Λ → ℂ) (Xs : Matrix Λ Λ ℂ) (va : Λ → ℂ) (Xa : Matrix Λ Λ ℂ), 0 < Cq →
      (s : ℝ) ≤ 1 → (η = 0 → (s : ℝ) < 1) → sa ≤ s →
      Q₁ M Λ (walkMatrix cd Λ) E η Cq s sa vs Xs va Xa → Q₂ M Λ (walkMatrix cd Λ) E η (K * Cq) s sa vs Xs va Xa)
    (h₁ : Part Q₁) : Part Q₂ := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨K, hK, hQ⟩ := h a b' ha hab hb' cstar hcs hcs'
  obtain ⟨C₁, hC₁, k₁⟩ := h₁ a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨C₁, hC₁, fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  obtain ⟨q₁, hq₁, l₁⟩ := k₁ Cpr hCpr CH Cpos hCH hCpos b hb
  refine ⟨q₁, hq₁, fun q hq Cmom Cop hCmom hCop => ?_⟩
  obtain ⟨Cq, c, hCq, hc, M₁, j₁⟩ := l₁ q hq Cmom Cop hCmom hCop
  refine ⟨K * Cq, c, by positivity, hc, max M₁ 1, fun M hM n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  have p₁ := j₁ M ((le_max_left _ _).trans hM) n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp
  have hsub : Bad Q₂ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop (K * Cq) W gp ⊆
      Bad Q₁ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp := by
    intro ω hω
    simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
    exact fun hn' => hω fun s hs sa hsa hk hh => hQ M n Λ hΛ cd hcd hdeg E haE hEb η hη Cq s sa _ _ _ _ hCq
      (hs s le_rfl).1 (hs s le_rfl).2.1 hsa (hn' s hs sa hsa hk hh)
  refine (measure_mono hsub).trans (p₁.trans (ENNReal.ofReal_le_ofReal ?_))
  exact tail_mono ((le_max_right _ _).trans hM) (le_mul_of_one_le_left hCq.le hK) le_rfl

/-- The relative-norm part for the centred matrices `C°_τ` of the two data. -/
def circClause : Clause := fun M Λ S E η Cq s sa vs Xs va Xa =>
  let z : ℂ := ⟨E, η⟩
  let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
  let 𝒬 := cellAverage (M6.singletonGrid Λ)
  let Δ : ℂ := specGap z (conj z)
  let vS : ℂ := vStarPair m (conj m)
  relNorm (energyForm S (1 - s) ‖Δ‖)
      (centredCirc S (1 - s) Δ vS Xs (transformT 𝒬 (1 - s) Δ vS vs) -
        centredCirc S (1 - s) Δ vS (continuation S (s - sa) Xa) (transformT 𝒬 (1 - s) Δ vS va)) ≤
    ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ))

lemma circClause_mono : circClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCC h => ebound_mono hCC h

/-- **Step 5, the diagonal**: the trace part and the `C°` part give the relative-norm part of the distance. -/
theorem part_centred_of_circ (hFl : QD.M1FloorClaim.Stmt) (hT : Part traceClause) (hC : Part circClause) :
    Part centredClause := by
  refine Part.imp_live (fun a b' ha hab hb' cstar hc0 hc1 => ?_) (hT.and hC traceClause_mono circClause_mono)
  set A' : ℝ := max |a| |b'| with hA'
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  set c₀ : ℝ := min 1 √((4 - A' ^ 2) / 64) with hc₀
  have hc₀0 : 0 < c₀ := by
    refine lt_min one_pos (Real.sqrt_pos.2 ?_)
    have : 0 ≤ A' := (abs_nonneg a).trans (le_max_left _ _)
    nlinarith
  have hK : 1 ≤ 1 + 1 / c₀ ^ 2 := by
    have : 0 < 1 / c₀ ^ 2 := by positivity
    linarith
  refine ⟨1 + 1 / c₀ ^ 2, hK, fun M n Λ hΛ cd hcd hdeg E haE hEb η hη Cq s sa vs Xs va Xa hCq hs1 hsη hsa
    ⟨hTr, hCi⟩ => ?_⟩
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · exact h.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; exact zero_le_one
    · exact h.2
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg haE).trans ((neg_le_abs a).trans (le_max_left _ _))
  set m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E with hmdef
  obtain ⟨-, -, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 hmdef
  have hΔ : specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩) = (η : ℂ) := QD.Lib.SpecGapConj.specGap_conj E η
  have hΔn : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  have hτ : 0 ≤ 1 - (s : ℝ) := by linarith
  have hτη : 0 < 1 - (s : ℝ) + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · subst h
      linarith [hsη rfl]
  have hM0 : 0 ≤ Cq * (M : ℝ) ^ (-0.516 : ℝ) := mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  simp only [traceClause, circClause, centredClause, cellAverage_singletonGrid, Matrix.mul_one] at hTr hCi ⊢
  rw [← hmdef, hΔ, vStarPair_conj, hΔn] at hCi ⊢
  rw [centredC_sub_eq _ _ (η : ℂ) (m.im : ℂ)]
  refine (Lib.RelNorm.relNorm_add_le _ _ _).trans ?_
  have hdiag : relNorm (energyForm (walkMatrix cd Λ) (1 - s) η) (Matrix.diagonal (alphaTau (1 - s) (η : ℂ) (m.im : ℂ) •
      ((transformT 1 (1 - s) (η : ℂ) (m.im : ℂ) vs)ᵀ *ᵥ (fun _ => 1) -
        (transformT 1 (1 - s) (η : ℂ) (m.im : ℂ) va)ᵀ *ᵥ (fun _ => 1)))) ≤
      ENNReal.ofReal (1 / c₀ ^ 2 * (Cq * (M : ℝ) ^ (-0.516 : ℝ))) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      obtain ⟨a₀, rfl⟩ := hΛ
      have : IsEmpty (cube a₀ 0) := ⟨fun x => by
        have hx := Finset.mem_Icc.1 x.2
        have h1 := hx.1 0
        have h2 := hx.2 0
        simp only [Nat.cast_zero, add_zero] at h1 h2
        linarith⟩
      exact relNorm_le_of_isEmpty _ _ _
    · have hbx : IsBox Λ := by
        obtain ⟨a₀, rfl⟩ := hΛ
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn0
        exact ⟨fun i => a₀ i + 1, fun i => a₀ i + n, fun i => by dsimp only; linarith, rfl⟩
      have hfl := (hFl cstar hc0 hc1 Λ hbx cd hcd hdeg (1 - s) η η hτ hη0 le_rfl hτη).2.2.1
      refine (relNorm_centredDiag_le hτ hη0 hτη hfl hc₀0 (min_le_left _ _)
        ((min_le_right _ _).trans hmim) vs va).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_left hTr (by positivity)
  refine (add_le_add hCi hdiag).trans ?_
  rw [← ENNReal.ofReal_add hM0 (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end QD.M6Relative
