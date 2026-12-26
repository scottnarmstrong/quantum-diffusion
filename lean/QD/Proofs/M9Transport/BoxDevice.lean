module

public import QD.Proofs.M9Transport.Device
public import QD.Statements.M8.Box

/-!
# Lemma 14.8: Proposition 13.2 for every `Θ = C_cnt B^j M^{0.9}` (proof of Lemma 14.8)

Proposition 13.2 asks `Θ ≥ M^{0.9}`. For the finitely many `j` with `κ = C_cnt B^j < 1` apply it at `Θ' = M^{0.9}` with
`c_box' = c_box κ` (`box_params`: same `ℓ_in`, `n_obs`, case), and take `M₀` the maximum over these `j` (with one more index
for all `j` with `κ ≥ 1`, where `c_box' = c_box`). The exception `e^{-2Θ'}` is at most `e^{-2Θ}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.M9Transport

/-- `c_box κ / max(κ, 1) = c_box` when `κ ≥ 1`. -/
lemma cbox_div_max {cbox κ : ℝ} (hκ : 1 ≤ κ) : cbox * κ / max κ 1 = cbox := by
  rw [max_eq_left hκ, mul_div_assoc, div_self (by linarith), mul_one]

/-- **Proposition 13.2 with the device**, uniformly in `j`. -/
theorem box_device (hBox : QD.Box.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∃ qin₀ : ℝ, ∀ qin : ℝ, qin₀ ≤ qin →
    ∃ cB CB : ℝ, 0 < cB ∧ 0 < CB ∧ ∀ cbox Ccnt B : ℝ, 0 < cbox → 0 < Ccnt → 1 < B → ∀ Cgrid : ℝ, 0 < Cgrid →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ,
    ∀ ℓ : ℝ, ((M : ℝ) ^ (0.9 : ℝ) * max (Ccnt * B ^ j) 1) ^ b₁ ≤ ℓ →
      ℓ ≤ ((M : ℝ) ^ (0.9 : ℝ) * max (Ccnt * B ^ j) 1) ^ b₂ →
    ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ (M8.sideLength ℓ) →
    ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)) cbox) →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ s₀ : ℝ≥0, (s₀ : ℝ) = M8.startTime (M8.ellIn M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j))) →
    (M8.IsSmallOrbitalCase M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)) →
      (9 / 10 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ E ℓ
        (M8.ellIn M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j))) Λobs (hermitianBM (walkMatrix c Λ) W s₀ ω)}) →
    P {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        M8.BoxBounds cB CB E ℓ (M8.ellIn M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)))
          (M8.nObs M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)) cbox) Λobs (hermitianBM (walkMatrix c Λ) W 1 ω) Y ∧
        (¬ M8.IsSmallOrbitalCase M (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)) → M8.BoxDiagBound CB Λobs Y)} ≤
      ENNReal.ofReal (Real.exp (-(2 * (Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j))))) := by
  obtain ⟨μ₀, hμ₀, h1⟩ := hBox cstar hc0 hc1 a b ha hab hb Cpr hCpr
  refine ⟨μ₀, hμ₀, fun b₁ b₂ hb₁ hb₁₂ => ?_⟩
  obtain ⟨qin₀, h2⟩ := h1 b₁ b₂ hb₁ hb₁₂
  refine ⟨qin₀, fun qin hq => ?_⟩
  obtain ⟨cB, CB, hcB, hCB, h3⟩ := h2 qin hq
  refine ⟨cB, CB, hcB, hCB, fun cbox Ccnt B hcbox hCcnt hB Cgrid hCgrid => ?_⟩
  have hκ : ∀ i : ℕ, 0 < Ccnt * B ^ i := fun i => mul_pos hCcnt (pow_pos (by linarith) i)
  have hcb : ∀ i : ℕ, 0 < cbox * (Ccnt * B ^ i) / max (Ccnt * B ^ i) 1 := fun i =>
    div_pos (mul_pos hcbox (hκ i)) (lt_of_lt_of_le one_pos (le_max_right _ _))
  choose Mf hMf using fun i : ℕ => h3 _ (hcb i) Cgrid hCgrid
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / Ccnt) hB
  have hκN : ∀ i, N ≤ i → 1 ≤ Ccnt * B ^ i := by
    intro i hi
    have h1 : 1 / Ccnt < B ^ i := hN.trans_le (pow_le_pow_right₀ hB.le hi)
    rw [div_lt_iff₀ hCcnt] at h1
    linarith
  refine ⟨∑ i ∈ Finset.range (N + 1), ⌈Mf i⌉₊ + 2, fun M hM j ℓ hℓ₁ hℓ₂ E hE Λ hΛ Λobs hsub hobs c hc hdeg 𝒢 h𝒢
    Ω mΩ P ℱ W hW s₀ hs₀ hsmall => ?_⟩
  have hM2 : 2 ≤ M := le_trans (Nat.le_add_left _ _) hM
  set i := min j N with hi
  have hMi : Mf i ≤ M := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈Mf i⌉₊ ≤ ∑ i ∈ Finset.range (N + 1), ⌈Mf i⌉₊ :=
      Finset.single_le_sum (f := fun i => ⌈Mf i⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)))
    exact_mod_cast this.trans (le_trans (Nat.le_add_right _ _) hM)
  have hcbij : cbox * (Ccnt * B ^ i) / max (Ccnt * B ^ i) 1 = cbox * (Ccnt * B ^ j) / max (Ccnt * B ^ j) 1 := by
    rcases le_total j N with h | h
    · rw [hi, min_eq_left h]
    · rw [hi, min_eq_right h, cbox_div_max (hκN N le_rfl), cbox_div_max (hκN j h)]
  set m := (M : ℝ) ^ (0.9 : ℝ) with hm
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hm1 : 1 ≤ m := Real.one_le_rpow hM1 (by norm_num)
  set κ := Ccnt * B ^ j with hκdef
  have eΘ : Ccnt * (m * B ^ j) = κ * m := by rw [hκdef]; ring
  rw [eΘ] at hobs h𝒢 hs₀ hsmall ⊢
  obtain ⟨hn, hl, hiff, heq⟩ := box_params hM2 (hκ j) cbox
  have hT1 : 1 ≤ m * max κ 1 := one_le_mul_of_one_le_of_one_le hm1 (le_max_right _ _)
  have hsetup : M8.IsSetup M b₁ b₂ (cbox * κ / max κ 1) (m * max κ 1) ℓ :=
    ⟨hb₁, hb₁₂, hcb j, le_mul_of_one_le_right (by positivity) (le_max_right _ _), hℓ₁, hℓ₂⟩
  have hcell : 1 ≤ M8.cellSide (m * max κ 1) := by
    unfold M8.cellSide
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hT1 (by norm_num))
  have h := hMf i M hMi (m * max κ 1) ℓ (hcbij ▸ hsetup) hcell E hE Λ hΛ Λobs hsub (by rw [hcbij, hn]; exact hobs) c hc
    hdeg 𝒢 (by rw [hl]; exact h𝒢) Ω mΩ P ℱ W hW s₀ (by rw [hl]; exact hs₀)
    (fun hs => by
      have := hsmall (hiff.1 hs)
      rw [hl]; exact this)
  rw [hcbij, hn, hl] at h
  refine (le_trans (le_of_eq ?_) h).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · congr 1; ext ω
    exact not_congr (exists_congr fun Y => and_congr Iff.rfl (imp_congr (not_congr hiff).symm Iff.rfl))
  · have : κ * m ≤ m * max κ 1 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith

end QD.M9Transport
