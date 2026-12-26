module

public import QD.Statements.M13.RowsLastIntervalClaim
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.Exist.ExistLevel
import QD.Lib.BulkInterval
import QD.Lib.CubeBox
import QD.Lib.HeightLength
import QD.Lib.MomentKernel
import QD.Lib.OppositeSigns
import QD.Lib.SmoothCompare

/-!
# Proof of the claim `RowsLastIntervalClaim` ((18.11)), §18.3

`h_b = r J^{-ν₂} > J^2` and `r^2 η ≤ J^{ν₁} < J^{2 ν₂}` give `s_J < s_b < 1` and `heightLength (1 - s_b) η = h_b`. The event of
§18 contains the continuation error of Proposition 11.1 from the prescribed time `s_b`, and "the factor multiplying this norm
in
the distance" is `τ + η = h^{-2}` for equal signs and `τ + |Δ| ≥ h^{-2}` for opposite signs. The signs with a lower first
resolvent follow by taking adjoints (`M1ContinuationClaim`, the two forms of the continuation).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate NNReal ENNReal

namespace QD.RowsLastIntervalClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `s_J < s_b < 1`, and the height at `s_b` is `h_b`. -/
lemma last_times {J r η ν₁ ν₂ : ℝ} (hJ : 1 < J) (hν : ν₁ < 2 * ν₂) (hν₂ : ν₂ < 0.001) (hr : J ^ (200 : ℝ) ≤ r)
    (hη : 0 < η) (hrη : r ^ 2 * η ≤ J ^ ν₁) :
    timeOf J < lastTime r J ν₂ η ∧ lastTime r J ν₂ η < 1 ∧
      heightLength (1 - lastTime r J ν₂ η) η = lastLength r J ν₂ ∧ 0 < lastLength r J ν₂ := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hh0 : 0 < lastLength r J ν₂ := mul_pos hr0 (Real.rpow_pos_of_pos hJ0 _)
  have hJh : J < lastLength r J ν₂ := by
    have h1 : J ^ (200 : ℝ) * J ^ (-ν₂) ≤ lastLength r J ν₂ :=
      mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hJ0.le _)
    rw [← Real.rpow_add hJ0] at h1
    refine lt_of_lt_of_le ?_ h1
    have h2 : (1 : ℝ) < 200 + -ν₂ := by
      norm_num at hν₂ ⊢
      linarith
    exact (Real.rpow_one J).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hJ h2)
  have hsq : lastLength r J ν₂ ^ (-2 : ℝ) = (lastLength r J ν₂ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hh0.le, Real.rpow_two]
  have hηh : η * lastLength r J ν₂ ^ 2 < 1 := by
    have e : η * lastLength r J ν₂ ^ 2 = r ^ 2 * η * (J ^ (-ν₂)) ^ 2 := by
      unfold lastLength
      ring
    have e' : (J ^ (-ν₂)) ^ 2 = J ^ (-(2 * ν₂)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
      congr 1
      push_cast
      ring
    rw [e, e']
    calc r ^ 2 * η * J ^ (-(2 * ν₂)) ≤ J ^ ν₁ * J ^ (-(2 * ν₂)) :=
          mul_le_mul_of_nonneg_right hrη (Real.rpow_nonneg hJ0.le _)
      _ = J ^ (ν₁ + -(2 * ν₂)) := (Real.rpow_add hJ0 _ _).symm
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hJ (by linarith)
  have hηlt : η < lastLength r J ν₂ ^ (-2 : ℝ) := by
    rw [hsq, inv_eq_one_div, lt_div_iff₀ (pow_pos hh0 2)]
    exact hηh
  have hτ : lastLength r J ν₂ ^ (-2 : ℝ) < J ^ (-2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hJ0 hJh (by norm_num)
  refine ⟨?_, ?_, ?_, hh0⟩
  · unfold timeOf lastTime lastTau
    linarith
  · unfold lastTime lastTau
    linarith
  · have e : 1 - lastTime r J ν₂ η + η = lastLength r J ν₂ ^ (-2 : ℝ) := by
      unfold lastTime lastTau
      ring
    rw [heightLength, e, ← Real.rpow_mul hh0.le]
    norm_num

/-- Reversing both signs takes the adjoint of the two-resolvent matrix. -/
lemma twoRes_signed_not (u₂ u₁ : Bool) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes (M13.signedRes (!u₂) A) (M13.signedRes (!u₁) B) =
      (twoRes (M13.signedRes u₂ A) (M13.signedRes u₁ B))ᴴ := by
  rw [← QD.Lib.OppositeSigns.twoRes_conjTranspose_conjTranspose]
  cases u₂ <;> cases u₁ <;> simp [M13.signedRes]

/-- The continuation commutes with the adjoint, for a self-adjoint walk, from the two forms of (5.20). -/
lemma continuation_adjoint {S : Matrix Λ Λ ℝ} (hS : (cplx S)ᴴ = cplx S) {δ : ℝ} {X : Matrix Λ Λ ℂ}
    (h : IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹) :
    IsUnit (1 - (δ : ℂ) • (Xᴴ * cplx S)) ∧ continuation S δ Xᴴ = (continuation S δ X)ᴴ := by
  have e : (1 - (δ : ℂ) • (cplx S * X))ᴴ = 1 - (δ : ℂ) • (Xᴴ * cplx S) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hS,
      Complex.star_def, Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · rw [← e, ← Matrix.star_eq_conjTranspose]
    exact h.1.star
  · rw [h.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, e, continuation]

/-- Dividing the distance by the factor `a` in front of the norm. -/
lemma le_of_factor {a N Cp C H : ℝ} (ha : 0 < a) (h : a * N ≤ Cp * H) (hC : Cp ≤ C) (hH : 0 ≤ H) : N ≤ C * H * a⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hC hH)

/-- **The claim `RowsLastIntervalClaim`** (§18.3). -/
theorem proof : QD.M1ContinuationClaim.Stmt → QD.ExistLevel.Stmt → QD.RowsLastIntervalClaim.Stmt := by
  intro hCont _ cstar hc0 hc1 a₀ b₀ _ _ _
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp _ _ _ _ _ _ Cemp _ _ _ _ cD ν ν₁ ν₂ _ _ hexp a b _ _ _ κ _ _ _ _ => ?_⟩
  refine ⟨max κ.Cprop 1, 1, 1, lt_of_lt_of_le one_pos (le_max_right _ _), one_pos, fun μ _ _ M hM c hc hdeg j r hlev
    Λ _ hcube 𝒢 E _ 𝓛 Ta _ h𝓛 Hs _ hev => ?_⟩
  intro J S sJ e he hη hrη z₁ hz₁ z₂ hz₂ _ up₁ up₂ η sb hsb
  have hB : 1 ≤ p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith
  have hJ : 1 < J := by
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
    exact (Real.one_lt_exp_iff.2 (Real.rpow_pos_of_pos hM0 _)).trans_le (QD.Lib.BulkInterval.lengthJ_zero_le hB j)
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  obtain ⟨-, hν₂, hν₁, -, -, h20⟩ := hexp
  have hν₂' : ν₂ < 0.001 := hν₂.trans_le (min_le_right _ _)
  obtain ⟨hlo, hhi, hheight, hh0⟩ := last_times (η := η) hJ (by linarith) hν₂' hlev.1 hη hrη
  have hsJ0 : 0 ≤ timeOf J := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hJ.le (by norm_num : (-2 : ℝ) ≤ 0)
    unfold timeOf
    linarith
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ hsJ0
  have hsbc : (sb : ℝ) = lastTime r J ν₂ η := Real.coe_toNNReal _ (hsJ0.trans hlo.le)
  refine ⟨hsJ ▸ hlo, hhi, fun s hs hs1 gs gb hgs hgb => ?_⟩
  have hF : M7.finalTime ⌈r ^ 4⌉₊ η = 1 := ite_eq_right hη.ne'
  have hsF : (M7.finalTime ⌈r ^ 4⌉₊ η).toNNReal = 1 := by rw [hF, Real.toNNReal_one]
  have hsb1 : sb ≤ 1 := hs.trans hs1
  have hsJb : sJ ≤ sb := by
    rw [← NNReal.coe_le_coe, hsJ, hsbc]
    exact hlo.le
  -- the continuation error of Proposition 11.1 from `s_b`
  have hprop := (hev e he).2.2.1 sb (Finset.mem_insert_of_mem hsb) (by rw [hsF]; exact hsb1)
  rw [hsF] at hprop
  obtain ⟨hex, -, -, hat⟩ := hprop
  have hex0 : ∀ z, ∃ g : Λ → ℂ, z ∈ e.2.2 → M4.IsStabilityBranch (Hs sJ) S sJ z g := by
    intro z
    by_cases hz : z ∈ e.2.2
    · obtain ⟨g, hg⟩ := hex sJ le_rfl (hsJb.trans hsb1) z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose g₀ hg₀ using hex0
  have hcont := (hat s (hsJb.trans hs) hs1 g₀ gs gb hg₀ hgs hgb).2.2.2.2.2.2 hs z₂ hz₂ z₁ hz₁
  dsimp only at hcont
  obtain ⟨hUo, hUs, hsame, hopp, -⟩ := hcont
  -- the two signs with an upper first resolvent
  have him : ∀ z ∈ e.2.2, z.im = η := by
    intro z hz
    rcases (h𝓛 e he).2 with h | h
    · exact absurd h.1 hη.ne'
    · exact (h.2.2.1 z hz).1
  set H : ℝ := lastLength r J ν₂ ^ (-0.1 : ℝ) with hHdef
  have hH : 0 ≤ H := Real.rpow_nonneg hh0.le _
  have hgt : heightLength (1 - (sb : ℝ)) η = lastLength r J ν₂ := by rw [hsbc, hheight]
  have hτ : 0 < 1 - (s : ℝ) + η := by
    have : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
    linarith
  have hsq : heightLength (1 - (s : ℝ)) η ^ 2 = (1 - (s : ℝ) + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq hτ
  have hC : κ.Cprop ≤ max κ.Cprop 1 := le_max_left _ _
  have hC0 : 0 ≤ max κ.Cprop 1 := zero_le_one.trans (le_max_right _ _)
  set A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := shiftedResolvent (Hs s) S s z₂ (gs z₂) with hA
  set B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := shiftedResolvent (Hs s) S s z₁ (gs z₁) with hB'
  set A' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := shiftedResolvent (Hs sb) S sb z₂ (gb z₂) with hA'
  set B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := shiftedResolvent (Hs sb) S sb z₁ (gb z₁) with hB''
  have key : ∀ u : Bool,
      IsUnit (1 - ((s - sb : ℝ) : ℂ) • (twoRes (M13.signedRes true A') (M13.signedRes u B') * cplx S)) ∧
      ‖twoRes (M13.signedRes true A) (M13.signedRes u B) -
          continuation S (s - sb) (twoRes (M13.signedRes true A') (M13.signedRes u B'))‖ ≤
        max κ.Cprop 1 * H * heightLength (1 - s) η ^ 2 := by
    intro u
    rw [hsq]
    cases u
    · have h := hopp hη
      rw [hgt] at h
      have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hH)).1
        ((le_add_self.trans (le_self_add.trans h)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hH)))
      have hΔ := QD.Lib.OppositeSigns.le_norm_specGap_conj (him z₂ hz₂) (him z₁ hz₁)
      exact ⟨hUo, le_of_factor hτ ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hΔ) (norm_nonneg _)).trans h')
        le_rfl hH⟩
    · refine ⟨hUs, le_of_factor hτ ?_ hC hH⟩
      rw [hgt] at hsame
      exact hsame
  have hadj : (cplx S)ᴴ = cplx S :=
    QD.Lib.Smooth.cplx_conjTranspose (QD.Lib.Smooth.isWalk_walkMatrix c (fun x i => hc0.le.trans (hc x i)) hdeg)
  have hbox : IsBox Λ := by
    have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hlev.1
    exact QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube (Nat.one_le_ceil_iff.2 (pow_pos hr0 4))
  have htwo := (hCont cstar hc0 hc1 Λ hbox c hc hdeg).1
  change IsUnit (1 - ((s - sb : ℝ) : ℂ) • (twoRes (M13.signedRes up₂ A') (M13.signedRes up₁ B') * cplx S)) ∧
    ‖twoRes (M13.signedRes up₂ A) (M13.signedRes up₁ B) -
        continuation S (s - sb) (twoRes (M13.signedRes up₂ A') (M13.signedRes up₁ B'))‖ ≤
      max κ.Cprop 1 * H * heightLength (1 - s) η ^ 2
  cases up₂
  · have k := key (!up₁)
    have ht := continuation_adjoint hadj (htwo (s - sb) _ k.1)
    have e1 := twoRes_signed_not true (!up₁) A B
    have e2 := twoRes_signed_not true (!up₁) A' B'
    rw [Bool.not_true, Bool.not_not] at e1 e2
    rw [e1, e2, ht.2, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact ⟨ht.1, k.2⟩
  · exact key up₁

end QD.RowsLastIntervalClaim
