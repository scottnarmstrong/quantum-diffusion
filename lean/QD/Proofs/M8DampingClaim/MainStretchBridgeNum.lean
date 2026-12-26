module

public import QD.Proofs.M8DampingClaim.MainStretchLive
public import QD.Proofs.M8DampingClaim.MainStretchConst
public import QD.Proofs.M8DampingClaim.Numeric
public import QD.Proofs.M8DampingClaim.MainUnionMem
public import QD.Lib.HeightLength

/-!
# Main part of (13.21): the numeric data of one stretch (proof of Lemma 13.8)

The deterministic part of the bridge from `stretch_core` (`MainStretchCore`) to `StretchHyp` (`MainUnion`).

* Comparisons of the lengths `h = (τ + η)^{-1/2}` through their squares (`le_heightLength`, `heightLength_le_of`,
  `heightLength_le_two_of`, `le_four_of_heightLength_le`) and the monotone ratio `h̃/h_j` (`ratio_of_later`: a time `t` with
  `h̃(t) ≤ 2h_j(t)` gives `h̃(s) ≤ 2h_j(s)` for `s ≤ t`).
* `LargeLength`: the conditions on a large initial length `ℓ_in` (thresholds of Lemma 7.12, Lemma 7.13, the bulk, the
  cutoff bound; (13.20) (`continuous_le`), the threshold (`threshold_le`), the radius (`large_length`)), and
  `exists_largeLength`.
* `stretchNum_of`: the numeric data `StretchNum` of one stretch between consecutive correction times, with `K = ℓ_in^{3C_vol}`,
  `n' = h̃(s_a)ℓ_in^{4·10⁻⁸}`, `d = n'/4`, `F_c = ℓ_in^{-10⁻⁸q_*}`, `b_T = b_tail`, `R = ℓ_in^{10⁻¹⁶}`, `A' = √max(a², b²)` and
  `E' = √s_fin E` (in `[min a 0, max b 0]`, not necessarily in `[a, b]`).

**Names.** `le_heightLength`, `heightLength_le_of`, `heightLength_le_two_of`, `le_four_of_heightLength_le`, `ratio_of_later`,
`LargeLength`, `exists_largeLength`, `stretchNum_of`.
-/

@[expose] public section

open Filter
open scoped NNReal

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Comparisons of lengths -/

lemma le_heightLength {x τ η : ℝ} (hx : 0 ≤ x) (hp : 0 < τ + η) (h : (τ + η) * x ^ 2 ≤ 1) :
    x ≤ heightLength τ η := by
  refine (pow_le_pow_iff_left₀ hx (show 0 ≤ heightLength τ η from Real.rpow_nonneg hp.le _) two_ne_zero).1 ?_
  rw [QD.Lib.HeightLength.heightLength_sq hp, inv_eq_one_div, le_div_iff₀ hp]
  linarith

lemma heightLength_le_of {x τ η : ℝ} (hx : 0 ≤ x) (hp : 0 < τ + η) (h : 1 ≤ (τ + η) * x ^ 2) :
    heightLength τ η ≤ x := by
  refine (pow_le_pow_iff_left₀ (show 0 ≤ heightLength τ η from Real.rpow_nonneg hp.le _) hx two_ne_zero).1 ?_
  rw [QD.Lib.HeightLength.heightLength_sq hp, inv_eq_one_div, div_le_iff₀ hp]
  linarith

lemma inv_eq_quarter_inv {x : ℝ} : (2 : ℝ) ^ 2 * x⁻¹ = (x / 4)⁻¹ := by
  rw [inv_div, div_eq_mul_inv]
  norm_num

lemma heightLength_le_two_of {τ₁ η₁ τ₂ η₂ : ℝ} (h1 : 0 < τ₁ + η₁) (h2 : 0 < τ₂ + η₂)
    (h : τ₂ + η₂ ≤ 4 * (τ₁ + η₁)) : heightLength τ₁ η₁ ≤ 2 * heightLength τ₂ η₂ := by
  refine (pow_le_pow_iff_left₀ (show 0 ≤ heightLength τ₁ η₁ from Real.rpow_nonneg h1.le _)
    (mul_nonneg zero_le_two (show 0 ≤ heightLength τ₂ η₂ from Real.rpow_nonneg h2.le _)) two_ne_zero).1 ?_
  rw [mul_pow, QD.Lib.HeightLength.heightLength_sq h1, QD.Lib.HeightLength.heightLength_sq h2, inv_eq_quarter_inv]
  exact inv_anti₀ (by positivity) (by linarith)

lemma le_four_of_heightLength_le {τ₁ η₁ τ₂ η₂ : ℝ} (h1 : 0 < τ₁ + η₁) (h2 : 0 < τ₂ + η₂)
    (h : heightLength τ₁ η₁ ≤ 2 * heightLength τ₂ η₂) : τ₂ + η₂ ≤ 4 * (τ₁ + η₁) := by
  have hs := pow_le_pow_left₀ (show 0 ≤ heightLength τ₁ η₁ from Real.rpow_nonneg h1.le _) h 2
  rw [mul_pow, QD.Lib.HeightLength.heightLength_sq h1, QD.Lib.HeightLength.heightLength_sq h2, inv_eq_quarter_inv,
    inv_le_inv₀ h1 (by positivity)] at hs
  linarith

/-- The ratio `h̃/h_j` increases in time: `h̃(t) ≤ 2h_j(t)` gives `h̃(s) ≤ 2h_j(s)` for `s ≤ t < 1`. -/
lemma ratio_of_later {s t η : ℝ} (hη : 0 ≤ η) (hst : s ≤ t) (ht : t < 1)
    (h : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η) :
    heightLength (1 - s) 0 ≤ 2 * heightLength (1 - s) η := by
  have h4 := le_four_of_heightLength_le (by linarith) (by linarith) h
  exact heightLength_le_two_of (by linarith) (by linarith) (by linarith)

/-! ### Large initial lengths -/

/-- The conditions on a large initial length `L`: `L ≥ 28`, `L ≥ X` (the thresholds collected by the bridge),
`L^{10⁻⁸} ≥ 8`, the radius bounds of `large_length` at `C_vol + 1`, (13.20) and the threshold of Lemma 7.13. -/
structure LargeLength (L X Cvol C C200 δ : ℝ) : Prop where
  ge28 : 28 ≤ L
  geX : X ≤ L
  eight : 8 ≤ L ^ ((10 : ℝ) ^ (-8 : ℤ))
  two_le : 2 ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ))
  log_le : (Cvol + 1) * Real.log L ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ))
  small : L ^ (-0.01 : ℝ) ≤ ((L ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ 2)⁻¹ / 10
  cont : ∀ ν₀ : ℝ, ν₀ ≤ 1 / 10 ^ 16 → ∀ n' h₀ : ℝ, 0 < h₀ → 0 ≤ n' → n' ≤ 2 * h₀ * L ^ (4 / 10 ^ 8 : ℝ) →
    C200 * (n' / h₀) ^ 200 * M3.incrementBound C (M3.lengthR L ν₀) (L ^ (1 / 1000 : ℝ)) (L ^ (-(4 / 100) : ℝ)) ≤
      L ^ (-(18 / 1000) : ℝ)
  thr : ∀ Cvol' : ℝ, 1 ≤ Cvol' →
    L ^ (-(18 / 1000) : ℝ) + C * √(L ^ (1 / 1000 : ℝ)) * √(bTail L Cvol') + bTail L Cvol' ≤ δ

lemma exists_largeLength (X Cvol : ℝ) {C C200 δ : ℝ} (hC : 0 < C) (hC200 : 0 < C200) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → LargeLength L X Cvol C C200 δ := by
  obtain ⟨L₁, -, h1⟩ := exists_large (a := (10 : ℝ) ^ (-8 : ℤ)) (by positivity) 8
  obtain ⟨L₂, h2⟩ := eventually_atTop.1 (QD.Lib.M8Shared.large_length (Cvol + 1))
  obtain ⟨L₃, -, h3⟩ := continuous_le hC hC200
  obtain ⟨L₄, -, h4⟩ := threshold_le hC.le hδ
  refine ⟨max (max (max 28 X) (max L₁ L₂)) (max L₃ L₄),
    le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (by norm_num))), fun L hL => ?_⟩
  have hA := le_of_max_le_left hL
  have hB := le_of_max_le_right hL
  have hA1 := le_of_max_le_left hA
  have hA2 := le_of_max_le_right hA
  obtain ⟨-, h22, h23, h24⟩ := h2 L (le_of_max_le_right hA2)
  exact ⟨le_of_max_le_left hA1, le_of_max_le_right hA1, h1 L (le_of_max_le_left hA2), h22, h23, h24,
    h3 L (le_of_max_le_left hB), h4 L (le_of_max_le_right hB)⟩

/-! ### The numeric data of one stretch -/

/-- `ℓ ≤ n = ⌈ℓ^{100}⌉`. -/
lemma le_sideLength {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ℓ ≤ (M8.sideLength ℓ : ℝ) :=
  (Real.self_le_rpow_of_one_le hℓ (by norm_num)).trans (Nat.le_ceil _)

/-- `log(n + M) ≤ R` from `n³, M² ≤ L^{C_vol}` and `(C_vol + 1) log L ≤ R`. -/
lemma log_le_of {L Cvol R : ℝ} {n : ℕ} (hM : 1 ≤ M) (hL : 2 ≤ L) (hn : (n : ℝ) ^ 3 ≤ L ^ Cvol)
    (hM2 : (M : ℝ) ^ 2 ≤ L ^ Cvol) (hlog : (Cvol + 1) * Real.log L ≤ R) : Real.log ((n : ℝ) + M) ≤ R := by
  have hL0 : 0 < L := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
  have hMM : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ hM1 (by norm_num)
  have hP : 0 < L ^ Cvol := Real.rpow_pos_of_pos hL0 _
  have h1 : (n : ℝ) + M ≤ L * L ^ Cvol := by nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hL0.ne' hP.ne', Real.log_rpow hL0] at h2
  linarith

variable {c : Cond} {ℓ ℓin Cvol a b E μ : ℝ} {qstar j : ℕ} {sa sb : ℝ≥0}

/-- The times of one stretch: `s₀ ≤ s_a`, `1 - s_b ≥ ℓ^{-2}`, `1 - s_a ≤ 4(1 - s_b)`, and the height bounds
`ℓ^{-2} ≤ η_j ≤ 2ℓ_in^{-2}`. -/
lemma stretch_times (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hj : j ≤ M8.jFin ℓ ℓin)
    (hsa : M8.IsCorrectionTime ℓ ℓin sa) (hsb : M8.IsCorrectionTime ℓ ℓin sb) (hab : (sa : ℝ) < sb)
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) :
    1 - (ℓin ^ 2)⁻¹ ≤ sa ∧ (ℓ ^ 2)⁻¹ ≤ 1 - sb ∧ 1 - (sa : ℝ) ≤ 4 * (1 - sb) ∧
      (ℓ ^ 2)⁻¹ ≤ M8.eta ℓ j ∧ M8.eta ℓ j ≤ 2 * (ℓin ^ 2)⁻¹ := by
  have hL0 : 0 < ℓin := by linarith
  have hℓ0 : 0 < ℓ := hL0.trans_le hLℓ
  have h1 := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hsa
  have h2 := le_finTime hL0 hLℓ hsb
  have h3 := QD.Lib.M8Shared.eta_le hL hLℓ hj
  rw [M8.startTime, rpow_neg_two hL0] at h1
  rw [M8.finTime, rpow_neg_two hℓ0] at h2
  rw [rpow_neg_two hL0] at h3
  refine ⟨h1, by linarith, one_sub_le_four_mul hL0 hLℓ hsa hsb hab hcons, ?_, h3⟩
  rw [M8.eta, rpow_neg_two hℓ0]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- **The numeric data of one stretch** (see the module docstring). -/
theorem stretchNum_of (hM : 1 ≤ M) (hL : 28 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hord : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol)
    (hq : (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * qstar) (hCvol : 0 < Cvol)
    (hcube : IsCubeOfSide Λ (M8.sideLength ℓ)) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hE : E ∈ Set.Icc a b)
    (hj : j ≤ M8.jFin ℓ ℓin) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 4)
    (hsa : M8.IsCorrectionTime ℓ ℓin sa) (hsb : M8.IsCorrectionTime ℓ ℓin sb) (hsab : (sa : ℝ) < sb)
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb))
    (hbulk : 1024 / (4 - max (a ^ 2) (b ^ 2)) ≤ ℓin) (hχ : ∀ v, |1 - stdCutoff v| ≤ ℓin)
    (h8 : 8 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))) (hlog : (Cvol + 1) * Real.log ℓin ≤ ℓin ^ ((10 : ℝ) ^ (-16 : ℤ))) :
    StretchNum c Λ M (M8.sideLength ℓ) ℓin (M8.param E ℓ j).re (M8.eta ℓ j) √(max (a ^ 2) (b ^ 2)) μ
      (M3.lengthR ℓin (1 / 10 ^ 16)) (ℓin ^ (3 * Cvol)) (heightLength (1 - sa) 0 * ℓin ^ (4 / 10 ^ 8 : ℝ) / 4)
      (ℓin ^ (-((10 : ℝ) ^ (-8 : ℤ) * qstar))) (heightLength (1 - sa) 0 * ℓin ^ (4 / 10 ^ 8 : ℝ)) (bTail ℓin Cvol)
      stdCutoff qstar sa sb := by
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓ := hL1.trans hLℓ
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨hs0, hsb1, h4, hηl, hηu⟩ := stretch_times hL1 hLℓ hj hsa hsb hsab hcons
  have hη0 := eta_nonneg hℓ0.le j
  have hℓ2 : ℓin ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hL0.le hLℓ 2
  have hn3 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
  have hl2 : (0 : ℝ) ≤ ℓ ^ 2 := sq_nonneg _
  have hP2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by linarith
  have h784 : (28 : ℝ) ^ 2 ≤ ℓin ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
  have hinv : (ℓin ^ 2)⁻¹ ≤ ((28 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) h784
  norm_num at hinv h784
  obtain ⟨hK1, hcard, hdir, hℓK, hdiam⟩ := size_facts hL1 hord (by linarith) hcube
  have hLL : ℓin ≤ ℓin ^ 2 := le_self_pow₀ hL1 two_ne_zero
  have hLK : ℓin ≤ ℓin ^ (3 * Cvol) := by linarith
  have he : (ℓin ^ 2)⁻¹ * ℓin ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hℓi : 0 < (ℓ ^ 2)⁻¹ := by positivity
  have hpos : ∀ u : ℝ, u ≤ sb → 0 < 1 - u + M8.eta ℓ j := fun u hu => by linarith
  have hup : ∀ u : ℝ, (sa : ℝ) ≤ u → 1 - u + M8.eta ℓ j ≤ 3 * (ℓin ^ 2)⁻¹ := fun u hu => by linarith
  have hsa1 : 0 < 1 - (sa : ℝ) + 0 := by linarith
  have hht : ℓin ≤ heightLength (1 - sa) 0 := le_heightLength hL0.le hsa1 (by
    have h1 := mul_le_mul_of_nonneg_right (show 1 - (sa : ℝ) + 0 ≤ (ℓin ^ 2)⁻¹ by linarith) (sq_nonneg ℓin)
    linarith)
  have hr1 : 1 ≤ ℓin ^ (4 / 10 ^ 8 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hh0 : 0 ≤ heightLength (1 - sa) 0 := Real.rpow_nonneg hsa1.le _
  have hn' : 2 ≤ heightLength (1 - sa) 0 * ℓin ^ (4 / 10 ^ 8 : ℝ) := by
    have := le_mul_of_one_le_right hh0 hr1
    linarith
  have hE' := QD.Lib.M8Shared.param_re_mem hE (by rw [M8.finTime]; linarith [Real.rpow_nonneg hℓ0.le (-2 : ℝ)]) j
  have hKe := energyBound_lt ha hab hb
  have hKe0 : 0 ≤ max (a ^ 2) (b ^ 2) := le_max_of_le_left (sq_nonneg a)
  have hn : ℓ ≤ (M8.sideLength ℓ : ℝ) := le_sideLength hℓ1
  have hK0 : 0 ≤ ℓin ^ (3 * Cvol) := by linarith
  have hfar := far_poly_le hL1 hCvol hq hK0 le_rfl (Real.rpow_nonneg hL0.le _) le_rfl (by linarith)
  have h_one : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → 1 ≤ heightLength (1 - u) (M8.eta ℓ j) := fun u hu1 hu2 =>
    le_heightLength zero_le_one (hpos u hu2) (by rw [one_pow, mul_one]; linarith [hup u hu1])
  have h_half : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j) :=
    fun u hu1 hu2 => le_heightLength (by linarith) (hpos u hu2) (by
      have h1 := mul_le_mul_of_nonneg_right (hup u hu1) (sq_nonneg (ℓin / 2))
      have e : 3 * (ℓin ^ 2)⁻¹ * (ℓin / 2) ^ 2 = 3 / 4 * ((ℓin ^ 2)⁻¹ * ℓin ^ 2) := by ring
      rw [e, he] at h1
      linarith)
  have h_n : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ M8.sideLength ℓ :=
    fun u hu1 hu2 => heightLength_le_of (by positivity) (hpos u hu2) (by
      have h1 : (ℓ ^ 2)⁻¹ ≤ 1 - u + M8.eta ℓ j := by linarith
      have h2 : ℓ ^ 2 ≤ (M8.sideLength ℓ : ℝ) ^ 2 := pow_le_pow_left₀ hℓ0.le hn 2
      have h3 : (ℓ ^ 2)⁻¹ * ℓ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      have h5 := mul_le_mul h1 h2 hl2 (hpos u hu2).le
      linarith)
  have h_log : Real.log ((M8.sideLength ℓ : ℝ) + M) ≤ M3.lengthR ℓin (1 / 10 ^ 16) := by
    have eR : M3.lengthR ℓin (1 / 10 ^ 16) = ℓin ^ ((10 : ℝ) ^ (-16 : ℤ)) := by
      rw [M3.lengthR]
      norm_num
    rw [eR]
    exact log_le_of hM (by linarith) (by linarith) (by linarith) hlog
  have h_n' : heightLength (1 - sa) (M8.eta ℓ j) ≤ heightLength (1 - sa) 0 * ℓin ^ (4 / 10 ^ 8 : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_nonpos hsa1 (by linarith) (by norm_num)) (le_mul_of_one_le_right hh0 hr1)
  exact
    { one_le_M := hM
      eta_pos := by rw [M8.eta]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hℓ0 _)
      eta_le := QD.Lib.M8Shared.eta_le_one hℓ1 hL hj
      re_le := Real.abs_le_sqrt (sq_le_energyBound hE')
      A_lt := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
      bulk := by rwa [Real.sq_sqrt hKe0]
      ell_pos := hL0
      mu_pos := hμ
      mu_le := hμ1
      start_le := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL1 hLℓ hsa
      sa_le := (NNReal.coe_lt_coe.1 hsab).le
      sb_lt := by linarith
      R_pos := Real.rpow_pos_of_pos hL0 _
      one_le_K := hK1
      card_le := hcard
      card_dir_le := hdir
      inv_eta_le := ((inv_le_comm₀ (hℓi.trans_le hηl) (by positivity)).2 hηl).trans hℓK
      diam_le := hdiam
      cut_le := fun v => (hχ v).trans hLK
      d_pos := div_pos (by linarith) (by norm_num)
      n'_ge := two_mul_quarter_add_one_le hn'
      far_le := fun u _ hu2 => far_value_le hL1 h8 (by linarith) (Real.rpow_nonneg (by linarith) _)
        (heightLength_le_two_mul hL0 hLℓ hsa hsb hsab hcons hu2)
      Fc_nonneg := Real.rpow_nonneg hL0.le _
      var_le := hfar.1
      drift_le := hfar.2
      one_le_h := h_one
      h_le_two := fun u _ hu2 => heightLength_le_two_of (hpos u hu2) (hpos sa hsab.le) (by linarith)
      h_le_n := h_n
      half_le_h := h_half
      log_le := h_log
      h_le_n' := h_n' }

end QD.M8DampingClaim
