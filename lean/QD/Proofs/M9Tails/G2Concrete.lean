module

public import QD.Proofs.M9Tails.G2
public import QD.Lib.M9RemovalProfile

/-!
# Lemma 14.18, third conclusion: (G2) on the boxes of side `ℓ_J`

`QD.M9Tails.g2_box` with `D = J^{γ₁}` (the removal bounds on the diagonal blocks and on `Im G_{xx}`), `Ω = J^{1/2+γ₁}` (the
diagonal change of (14.28)) and `|Q| ≥ ℓ_J³ ≥ J^{1.8}`: both losses are at most `2J^{-0.0001}` for `γ₁ ≤ 10⁻⁴`. A box with
sides at least `ℓ_J` has sides at least `ℓ_{J_-}`, so the corrected bounds of Lemma 14.16 apply on it.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `y ≤ c^k` gives `y^{1/k} ≤ c`. -/
lemma rpow_one_div_le_of_le_pow {y c : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hc : 0 ≤ c) (h : y ≤ c ^ k) :
    y ^ (1 / (k : ℝ)) ≤ c := by
  rw [one_div]
  calc y ^ (k : ℝ)⁻¹ ≤ (c ^ k) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow hy h (by positivity)
    _ = c := Real.pow_rpow_inv_natCast hc hk

/-- The losses of `QD.M9Tails.g2_box` at `D = J^{γ₁}`, `Ω = J^{1/2+γ₁}`, `|Q| ≥ J^{1.8}`. -/
lemma g2_numbers {γ1 J c : ℝ} (hγ' : γ1 ≤ 1 / 10000) (hJ : 1 ≤ J) (hc : J ^ (1.8 : ℝ) ≤ c) :
    (1 ^ 0 * 1 ^ 2 * (J ^ (1 / 2 + γ1)) ^ 2 / c) ^ (1 / ((0 + 2 : ℕ) : ℝ)) ≤ 2 * J ^ (-0.0001 : ℝ) ∧
      ((J ^ γ1) ^ 998 * (2 * (J ^ γ1) ^ 2) ^ 2 * (J ^ (1 / 2 + γ1)) ^ 2 / c) ^ (1 / ((998 + 2 : ℕ) : ℝ)) ≤
        2 * J ^ (-0.0001 : ℝ) := by
  have hJ0 : 0 < J := by linarith only [hJ]
  have hc0 : 0 < c := (Real.rpow_pos_of_pos hJ0 _).trans_le hc
  have hpow : ∀ (a : ℝ) (k : ℕ), (J ^ a) ^ k = J ^ (a * k) := fun a k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
  have hdiv : ∀ a : ℝ, J ^ a / c ≤ J ^ (a - 1.8) := fun a => by
    rw [Real.rpow_sub hJ0]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hJ0.le _) (Real.rpow_pos_of_pos hJ0 _) hc
  have htarget : ∀ k : ℕ, (2 * J ^ (-0.0001 : ℝ)) ^ k = 2 ^ k * J ^ ((-0.0001 : ℝ) * k) := fun k => by
    rw [mul_pow, hpow]
  have hmono : ∀ a b : ℝ, a ≤ b → J ^ a ≤ J ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hJ h
  constructor
  · refine rpow_one_div_le_of_le_pow (by norm_num) (by positivity) (by positivity) ?_
    rw [htarget, hpow]
    have e : (1 : ℝ) ^ 0 * 1 ^ 2 * J ^ ((1 / 2 + γ1) * ((2 : ℕ) : ℝ)) = J ^ (1 + 2 * γ1) := by
      norm_num
      ring_nf
    rw [show (0 + 2 : ℕ) = 2 from rfl, e]
    refine (hdiv _).trans ((hmono _ ((-0.0001 : ℝ) * ((2 : ℕ) : ℝ)) ?_).trans ?_)
    · push_cast
      linarith only [hγ']
    · have h1 : (1 : ℝ) ≤ 2 ^ 2 := by norm_num
      have h2 : 0 ≤ J ^ (-0.0001 * ((2 : ℕ) : ℝ)) := Real.rpow_nonneg hJ0.le _
      nlinarith only [h1, h2]
  · refine rpow_one_div_le_of_le_pow (by norm_num) (by positivity) (by positivity) ?_
    rw [htarget]
    have e : (J ^ γ1) ^ 998 * (2 * (J ^ γ1) ^ 2) ^ 2 * (J ^ (1 / 2 + γ1)) ^ 2 = 4 * J ^ (1004 * γ1 + 1) := by
      rw [mul_pow, hpow, hpow, hpow, hpow]
      have e1 : J ^ (1004 * γ1 + 1) = J ^ (γ1 * ((998 : ℕ) : ℝ)) * J ^ (γ1 * ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) *
          J ^ ((1 / 2 + γ1) * ((2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
        congr 1
        push_cast
        ring
      rw [e1]
      norm_num
      ring
    rw [e, mul_div_assoc]
    have h1 : J ^ (1004 * γ1 + 1) / c ≤ J ^ (-0.0001 * ((998 + 2 : ℕ) : ℝ)) := by
      refine (hdiv _).trans (hmono _ _ ?_)
      push_cast
      linarith only [hγ']
    have h2 : (4 : ℝ) ≤ 2 ^ (998 + 2) :=
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (998 + 2) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : 0 ≤ J ^ (1004 * γ1 + 1) / c := div_nonneg (Real.rpow_nonneg hJ0.le _) hc0.le
    exact mul_le_mul h2 h1 h3 (by positivity)

/-- A box with sides at least `ℓ_J` has at least `J^{1.8}` sites. -/
lemma rpow_le_card_of_isBox {J : ℝ} (hJ0 : 0 ≤ J) {Q : Finset (Fin 3 → ℤ)} (hQ : IsBoxWithSidesAtLeast (ellOf J) Q) :
    J ^ (1.8 : ℝ) ≤ (Q.card : ℝ) := by
  have h1 := pow_three_le_card_of_isBox (Nat.cast_nonneg _) hQ
  have h2 : J ^ (0.6 : ℝ) ≤ (ellOf J : ℝ) := Nat.le_ceil _
  have h3 : (J ^ (0.6 : ℝ)) ^ 3 = J ^ (1.8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
    norm_num
  rw [← h3]
  exact (pow_le_pow_left₀ (Real.rpow_nonneg hJ0 _) h2 3).trans h1

/-- **(G2) on the boxes of side `ℓ_J`**, from the removal bounds and the corrected (G2) on boxes of side `ℓ_{J_-}`. -/
theorem g2_concrete (hM : 1 ≤ M) {γ1 J Jm Cemp a : ℝ} (hγ : 0 ≤ γ1) (hγ' : γ1 ≤ 1 / 10000) (hJ : 1 ≤ J)
    (hJm : 0 ≤ Jm) (hJJ : Jm ≤ J) (hC : 0 ≤ Cemp) {Cpr q : ℝ}
    {G Gt : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gt : Λ → ℂ} {m : ℂ}
    (hg : ∀ x, g x = siteTrace G x) (hgt : ∀ x, gt x = siteTrace Gt x)
    (hGb : ∀ x y : Λ, matOpNorm (block G x y) ≤ J ^ γ1 * profile Cpr q J x.1 y.1)
    (hIm : ∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - ((J ^ (-γ1) : ℝ) : ℂ) • 1))
    (hd : Real.sqrt (∑ x : Λ, matOpNorm (block G x x - block Gt x x) ^ 2) ≤ J ^ (1 / 2 + γ1))
    (hcor : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q gt m ≤ a ∧ ExcessesAtMost Cemp a Q Gt gt) :
    ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf J) Q →
      rmsDeviation Q g m ≤ a + 2 * J ^ (-0.0001 : ℝ) ∧ ExcessesAtMost Cemp (a + 2 * J ^ (-0.0001 : ℝ)) Q G g := by
  intro Q hQΛ hQ
  have hJ0 : 0 < J := by linarith only [hJ]
  have hell : ellOf Jm ≤ ellOf J := Nat.ceil_mono (Real.rpow_le_rpow hJm hJJ (by norm_num [Numbers.cellExp]))
  have hQm : IsBoxWithSidesAtLeast (ellOf Jm) Q := by
    obtain ⟨lo, hi, h1, h2, h3⟩ := hQ
    exact ⟨lo, hi, h1, h2, fun i => (Nat.cast_le.2 hell).trans (h3 i)⟩
  have hcard : J ^ (1.8 : ℝ) ≤ (Q.card : ℝ) := rpow_le_card_of_isBox hJ0.le hQ
  obtain ⟨he1, he2⟩ := g2_numbers hγ' hJ hcard
  have hD : 1 ≤ J ^ γ1 := Real.one_le_rpow hJ hγ
  have hGd : ∀ x : Λ, matOpNorm (block G x x) ≤ J ^ γ1 := fun x => by
    have h := hGb x x
    rwa [QD.Lib.M9RemovalProfile.profile_self, mul_one] at h
  have hIm' : ∀ x : Λ, (matImPart (block G x x) - (((J ^ γ1)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := fun x => by
    rw [← Real.rpow_neg hJ0.le]
    exact hIm x
  have hsum : ∑ x : Λ, matOpNorm (block G x x - block Gt x x) ^ 2 ≤ (J ^ (1 / 2 + γ1)) ^ 2 :=
    (Real.sqrt_le_iff.1 hd).2
  exact g2_box hM hC hD Q hg hgt hGd hIm' hsum he1 he2 (hcor Q hQΛ hQm)

end QD.M9Tails
