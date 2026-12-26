module

public import QD.Defs.M8.Setup
public import QD.Defs.M9.Parameters
public import QD.Lib.CrudeMono
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools
public import QD.Lib.Walk
public import QD.Lib.HeightLength

/-!
# Tools of Lemma 14.4

Paper. The joint initial estimate is a union over the parameters `z_k`: `Slot` is what has to
hold at one parameter, given the bound of the Hamiltonian norm, and `prob_not_initial` sums the exceptional probabilities.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Start

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The initial estimate at one parameter `z`: the upper solution exists, and the clauses of Definition 13.1 hold for it
once
the input has norm at most `R`. -/
@[expose] def Slot (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (z : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ g : Λ → ℂ, IsUpperSolution H S (M8.startTime ℓin) z g ∧
    (matOpNorm H ≤ M8.radius ℓin → M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z H g)

/-- The number of parameters is crudely bounded. -/
lemma jFin_le_ceil {ℓ ℓin : ℝ} (hℓ : 0 < ℓ) (hℓin : 1 ≤ ℓin) : M8.jFin ℓ ℓin ≤ ⌈ℓ ^ 2⌉₊ := by
  refine Nat.sInf_le ?_
  change ℓin ^ (-10 : ℝ) ≤ 2 ^ ⌈ℓ ^ 2⌉₊ * ℓ ^ (-2 : ℝ)
  refine (Real.rpow_le_one_of_one_le_of_nonpos hℓin (by norm_num)).trans ?_
  rw [Real.rpow_neg hℓ.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
  have h : ∀ n : ℕ, (n : ℝ) ≤ 2 ^ n := fun n => by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact (Nat.le_ceil _).trans (h _)

/-- The union over the parameters `z_k`, `0 ≤ k ≤ j_fin`, and the norm bound. -/
lemma prob_not_initial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ)
    {Cpr qin μ₀ E ℓ ℓin : ℝ} (Λobs : Finset (Fin 3 → ℤ)) (H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hℓ : 4 ≤ ℓ)
    (hℓin : 1 ≤ ℓin) (hnorm : P {ω | ¬ matOpNorm (H ω) ≤ M8.radius ℓin} ≤ ENNReal.ofReal (1 / 20))
    (hslot : ∀ k ≤ M8.jFin ℓ ℓin, P {ω | ¬ Slot S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ k) (H ω)} ≤
      ENNReal.ofReal (ℓ ^ (-(10 : ℝ)))) :
    P {ω | ¬ M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (H ω)} ≤ ENNReal.ofReal (1 / 10) := by
  have hℓ0 : 0 < ℓ := by linarith
  set J := M8.jFin ℓ ℓin with hJ
  set p : ℝ := ℓ ^ (-(10 : ℝ)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hℓ0.le _
  set U : Set Ω := ⋃ k ∈ Finset.range (J + 1),
    {ω | ¬ Slot S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ k) (H ω)} with hU
  have hsub : {ω | ¬ M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (H ω)} ⊆
      {ω | ¬ matOpNorm (H ω) ≤ M8.radius ℓin} ∪ U := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hn : matOpNorm (H ω) ≤ M8.radius ℓin := not_not.1 hnot.1
    refine hω ⟨hn, fun k hk => ?_⟩
    have hk' : k ∈ Finset.range (J + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
    have h : Slot S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ k) (H ω) := by
      by_contra h
      exact hnot.2 (Set.mem_biUnion hk' h)
    obtain ⟨g, hg, hc⟩ := h
    exact ⟨g, hg, hc hn⟩
  have hUp : P U ≤ ENNReal.ofReal (((J + 1 : ℕ) : ℝ) * p) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal p) fun k hk => ?_).trans_eq ?_
    · exact hslot k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hsmall : ((J + 1 : ℕ) : ℝ) * p ≤ 1 / 20 := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * ℓ ^ 2 := by
      have h2 : (J : ℝ) ≤ (⌈ℓ ^ 2⌉₊ : ℝ) := Nat.cast_le.2 (jFin_le_ceil hℓ0 hℓin)
      have h3 : (⌈ℓ ^ 2⌉₊ : ℝ) < ℓ ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      have h4 : (16 : ℝ) ≤ ℓ ^ 2 := by nlinarith only [hℓ]
      push_cast
      linarith
    have h5 : p = (ℓ ^ 10)⁻¹ := by
      rw [hp, Real.rpow_neg hℓ0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h6 : (40 : ℝ) ≤ ℓ ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hℓ 8)
    refine (mul_le_mul_of_nonneg_right h1 hp0).trans ?_
    have e : 2 * ℓ ^ 2 * (ℓ ^ 10)⁻¹ = 2 / ℓ ^ 8 := by
      have e' : ℓ ^ 10 = ℓ ^ 2 * ℓ ^ 8 := by rw [← pow_add]
      rw [e']
      field_simp
    rw [h5, e, div_le_iff₀ (by positivity)]
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hnorm (hUp.trans (ENNReal.ofReal_le_ofReal hsmall))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The heights of the parameters: between `ℓ^{-2}` and `2 L^{-10}`. -/
lemma eta_bounds {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 ≤ L) (h0 : ℓ ^ (-2 : ℝ) ≤ L ^ (-10 : ℝ)) {k : ℕ}
    (hk : k ≤ M8.jFin ℓ L) : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ k ∧ M8.eta ℓ k ≤ 2 * L ^ (-10 : ℝ) := by
  have hpos : 0 ≤ ℓ ^ (-2 : ℝ) := Real.rpow_nonneg hℓ.le _
  refine ⟨le_mul_of_one_le_left hpos (one_le_pow₀ one_le_two), ?_⟩
  have h10 : 0 ≤ L ^ (-10 : ℝ) := Real.rpow_nonneg hL _
  cases k with
  | zero =>
    rw [M8.eta, pow_zero, one_mul]
    linarith
  | succ m =>
    have hm : m < M8.jFin ℓ L := by omega
    have h1 : M8.eta ℓ m < L ^ (-10 : ℝ) := not_le.1 (Nat.notMem_of_lt_sInf hm)
    have e : M8.eta ℓ (m + 1) = 2 * M8.eta ℓ m := by
      rw [M8.eta, M8.eta, pow_succ]
      ring
    rw [e]
    linarith

/-- `2 L^{-10} ≤ L^{-2}` for `L ≥ 2`. -/
lemma two_mul_rpow_le {L : ℝ} (hL : 2 ≤ L) : 2 * L ^ (-10 : ℝ) ≤ L ^ (-2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have e : L ^ (-10 : ℝ) = L ^ (-2 : ℝ) * L ^ (-8 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have h1 : L ^ (-8 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : L ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos hL
  have h3 := Real.rpow_nonneg hL0.le (-2)
  rw [e]
  nlinarith only [h1, h2, h3]

/-- At the time `s_L = 1 - L^{-2}` and a height `η ≤ 2 L^{-10}` the length lies between `L/2` and `L`. -/
lemma height_bounds {L η : ℝ} (hL : 2 ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 2 * L ^ (-10 : ℝ)) :
    L / 2 ≤ heightLength (1 - M8.startTime L) η ∧ heightLength (1 - M8.startTime L) η ≤ L := by
  have hL0 : 0 < L := by linarith
  have e : 1 - M8.startTime L = L ^ (-2 : ℝ) := by
    unfold M8.startTime
    ring
  have h2 : η ≤ L ^ (-2 : ℝ) := hη.trans (two_mul_rpow_le hL)
  have e2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
  have hτ : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  rw [e]
  set h := heightLength (L ^ (-2 : ℝ)) η with hh
  have h0 : 0 ≤ h := Real.rpow_nonneg (by linarith) _
  have hsq : h ^ 2 = (L ^ (-2 : ℝ) + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq (by linarith)
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero h0 ?_
    rw [hsq]
    have h3 : L ^ (-2 : ℝ) + η ≤ ((L / 2) ^ 2)⁻¹ := by
      have e3 : ((L / 2) ^ 2)⁻¹ = 4 * (L ^ 2)⁻¹ := by
        field_simp
        ring
      rw [e3, ← e2]
      linarith
    have h4 := inv_anti₀ (by linarith) h3
    rwa [inv_inv] at h4
  · refine le_of_pow_le_pow_left₀ two_ne_zero hL0.le ?_
    rw [hsq]
    have h3 : (L ^ 2)⁻¹ ≤ L ^ (-2 : ℝ) + η := by
      rw [← e2]
      linarith
    have h4 := inv_anti₀ (by positivity) h3
    rwa [inv_inv] at h4

/-- Loewner bounds of the imaginary part with room survive a perturbation of norm at most `δ`. -/
lemma loewner_shift {A B : Matrix (Fin M) (Fin M) ℂ} {c C δ r R : ℝ} (hδ : 0 < δ) (h : ‖B - A‖ ≤ δ)
    (h1 : (matImPart A - (c : ℂ) • 1).PosSemidef) (h2 : ((C : ℂ) • 1 - matImPart A).PosSemidef) (hr : r ≤ c - δ)
    (hR : C + δ ≤ R) :
    (matImPart B - (r : ℂ) • 1).PosSemidef ∧ ((R : ℂ) • 1 - matImPart B).PosSemidef := by
  set D := matImPart (B - A) with hD
  have hBA : matImPart B = matImPart A + D := by
    rw [hD]
    unfold matImPart
    rw [Matrix.conjTranspose_sub, ← smul_add]
    congr 1
    abel
  have hDn : ‖D‖ ≤ δ := (QD.Lib.MatImPart.norm_matImPart_le _).trans h
  obtain ⟨hm, hp⟩ := QD.Lib.CrudeMono.posSemidef_of_norm_le
    (QD.Lib.ImaginaryTools.isHermitian_matImPart (B - A)) hδ hDn
  have hnn : ∀ t : ℝ, 0 ≤ t → (((t : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun t ht =>
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 ht)
  constructor
  · have e : matImPart B - (r : ℂ) • 1 =
        (matImPart A - (c : ℂ) • 1) + ((δ : ℂ) • 1 + D) + (((c - δ - r : ℝ)) : ℂ) • 1 := by
      rw [hBA]
      push_cast
      module
    rw [e]
    exact (h1.add hp).add (hnn _ (by linarith))
  · have e : (R : ℂ) • 1 - matImPart B =
        ((C : ℂ) • 1 - matImPart A) + ((δ : ℂ) • 1 - D) + (((R - C - δ : ℝ)) : ℂ) • 1 := by
      rw [hBA]
      push_cast
      module
    rw [e]
    exact (h2.add hm).add (hnn _ (by linarith))

/-- A change of the diagonal block changes the site trace by at most its norm. -/
lemma norm_siteTrace_sub_le (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖block (G' - G) x x‖ ≤ δ) : ‖siteTrace G' x - siteTrace G x‖ ≤ δ := by
  have e : siteTrace G' x - siteTrace G x = (M : ℂ)⁻¹ * ∑ a : Fin M, block (G' - G) x x a a := by
    unfold siteTrace
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simpa using hδ
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ‖∑ a : Fin M, block (G' - G) x x a a‖ ≤ M * δ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (QD.Lib.Walk.norm_entry_le_norm _ a a).trans h).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hM'.le)).trans_eq ?_
  field_simp

/-- A power `T^{25}` of a length `T ≤ L^{1/b₃}` is at most `R = L^{10^{-16}}`. -/
lemma pow_le_radius {T L b₃ : ℝ} (hT : 1 ≤ T) (hb : 26000 * 10 ^ 16 < b₃) (h : T ^ b₃ ≤ L) :
    T ^ (25 : ℝ) ≤ M8.radius L := by
  have hT0 : 0 ≤ T := by linarith
  have hb0 : 0 < b₃ := lt_trans (by norm_num) hb
  have hL : 1 ≤ L := (Real.one_le_rpow hT hb0.le).trans h
  have e : T ^ (25 : ℝ) = (T ^ b₃) ^ (25 / b₃) := by
    rw [← Real.rpow_mul hT0, mul_div_cancel₀ _ hb0.ne']
  rw [e]
  refine (Real.rpow_le_rpow (Real.rpow_nonneg hT0 _) h (div_nonneg (by norm_num) hb0.le)).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  rw [div_le_iff₀ hb0]
  have e16 : (10 : ℝ) ^ (-16 : ℤ) * (26000 * 10 ^ 16) = 26000 := by norm_num
  have h0 : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity
  have := mul_lt_mul_of_pos_left hb h0
  rw [e16] at this
  linarith

end QD.M9Start
