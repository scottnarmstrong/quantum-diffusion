module

public import QD.Proofs.M8Distances.Step3KCorr
public import QD.Proofs.M8Distances.Step3Num
public import QD.Defs.M2.Directions

/-!
# Lemma 13.8, Step 3, Step 3: the numerics of the localized `C°` tail

* `root_card_le`, `dir_card_le`: `|roots| ≤ 4|Λ|`, `|directions| ≤ 9|Λ|M²` (the counts in the far sums).
* `farSum_le`: with `X ≥ 1` bounding `N`, `|Λ|`, `M²` and `1 + n² ≤ 2X`, the far sum `ε_f = N|Λ|²(2√(2w)√(#dirs + 1)δ + δ_D)`
  (`δ = ℓ_in^{-p}`, `δ_D = |roots|ℓ_in^{-p}`, `w = ℓ_in^{0.001}`) satisfies `(1 + n²)ε_f ≤ 88X⁶ℓ_inℓ_in^{-p}`.
* `circLoc_numerics_wide`: as `circLoc_numerics`, with the overlap `m ≤ ℓ_in^{0.0015}` (the overlap of the enlarged insertion
  boxes grows like a power of `ℓ_in^{3·10⁻⁸}(1 + log ℓ_in)^C`) and the threshold `ℓ_in^{-0.014}/(3C_f K_corr)`.
-/

@[expose] public section

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- At most `4|Λ|` roots. -/
lemma root_card_le : (Fintype.card (Root Λ) : ℝ) ≤ 4 * Fintype.card Λ := by
  have h := Fintype.card_le_of_injective (fun r : BondIndex Λ => r.1) Subtype.val_injective
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have e : Fintype.card (Root Λ) = Fintype.card Λ + Fintype.card (BondIndex Λ) := Fintype.card_sum
  have : Fintype.card (Root Λ) ≤ 4 * Fintype.card Λ := by omega
  exact_mod_cast this

/-- At most `9|Λ|M²` directions. -/
lemma dir_card_le : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 9 * Fintype.card Λ * (M : ℝ) ^ 2 := by
  have h₁ := Fintype.card_le_of_injective (fun r : SiteOffIndex Λ M => r.1) Subtype.val_injective
  have h₂ := Fintype.card_le_of_injective (fun r : BondIndex Λ => r.1) Subtype.val_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h₁ h₂
  have e : Fintype.card (CubeDirection Λ M) = Fintype.card Λ * M + (Fintype.card (SiteOffIndex Λ M) * 2 +
      Fintype.card (BondIndex Λ) * (M * (M * 2))) := by
    simp only [CubeDirection, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hM : M ≤ M * M := Nat.le_mul_self M
  have : Fintype.card (CubeDirection Λ M) ≤ 9 * Fintype.card Λ * M ^ 2 := by
    rw [e]
    have h3 : Fintype.card Λ * M ≤ Fintype.card Λ * (M * M) := Nat.mul_le_mul_left _ hM
    have h4 : Fintype.card (BondIndex Λ) * (M * (M * 2)) ≤ Fintype.card Λ * 3 * (M * (M * 2)) :=
      Nat.mul_le_mul_right _ h₂
    have h5 : Fintype.card (SiteOffIndex Λ M) * 2 ≤ Fintype.card Λ * (M * M) * 2 := Nat.mul_le_mul_right _ h₁
    nlinarith
  exact_mod_cast this

/-- **The far sum.** See the module docstring. -/
lemma farSum_le {X ℓin e N cΛ dir rt n2 : ℝ} (hX : 1 ≤ X) (hℓ : 1 ≤ ℓin) (he : 0 ≤ e) (hN0 : 0 ≤ N) (hN : N ≤ X)
    (hc0 : 0 ≤ cΛ) (hc : cΛ ≤ X) (hd0 : 0 ≤ dir) (hd : dir ≤ 9 * X ^ 2) (hr0 : 0 ≤ rt) (hr : rt ≤ 4 * X)
    (hn : 1 + n2 ≤ 2 * X) :
    (1 + n2) * (N * (cΛ ^ 2 * (2 * (√(2 * ℓin ^ (0.001 : ℝ)) * (√(dir + 1) * e)) + rt * e))) ≤
      88 * X ^ 6 * ℓin * e := by
  have hw : ℓin ^ (0.001 : ℝ) ≤ ℓin := Real.rpow_le_self_of_one_le hℓ (by norm_num)
  have hs1 : √(2 * ℓin ^ (0.001 : ℝ)) ≤ 2 * ℓin := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hs2 : √(dir + 1) ≤ 10 * X ^ 2 := by
    have h1 : √(dir + 1) ≤ dir + 1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    nlinarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hin : 2 * (√(2 * ℓin ^ (0.001 : ℝ)) * (√(dir + 1) * e)) + rt * e ≤ 44 * X ^ 2 * ℓin * e := by
    have h1 : √(2 * ℓin ^ (0.001 : ℝ)) * (√(dir + 1) * e) ≤ (2 * ℓin) * (10 * X ^ 2 * e) :=
      mul_le_mul hs1 (mul_le_mul_of_nonneg_right hs2 he) (by positivity) (by linarith)
    have h2 : rt * e ≤ 4 * X ^ 2 * ℓin * e := by
      have : rt ≤ 4 * X ^ 2 * ℓin := by nlinarith
      exact mul_le_mul_of_nonneg_right this he
    nlinarith
  have hc2 : cΛ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hc0 hc 2
  calc (1 + n2) * (N * (cΛ ^ 2 * (2 * (√(2 * ℓin ^ (0.001 : ℝ)) * (√(dir + 1) * e)) + rt * e)))
      ≤ (2 * X) * (X * (X ^ 2 * (44 * X ^ 2 * ℓin * e))) := by
        gcongr
    _ = 88 * X ^ 6 * ℓin * e := by ring

/-- **The localized numerics with a growing overlap.** See the module docstring. -/
lemma circLoc_numerics_wide {C₂ Cf Cvol : ℝ} (hC₂ : 0 ≤ C₂) (hCf : 1 ≤ Cf) (hCvol : 0 ≤ Cvol) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
    ∀ m r ε₀ εf e : ℝ, 0 ≤ m → m ≤ ℓin ^ (0.0015 : ℝ) → 0 ≤ r → r ≤ ℓin ^ (0.001 : ℝ) → 0 ≤ ε₀ →
      ε₀ ≤ ℓin ^ (-0.018 : ℝ) → 0 ≤ εf → εf ≤ ℓin ^ (-0.018 : ℝ) → e * εf ≤ ℓin ^ (-0.018 : ℝ) →
      C₂ * m * r * (ε₀ + εf) + C₂ * e * εf ≤ ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin) := by
  obtain ⟨L₀, hL₀, h⟩ := rpow_absorb_kCorr (C := 9 * C₂ * Cf) (a := 0.0155) (b := 0.014) (by positivity) hCvol
    (by norm_num)
  refine ⟨L₀, hL₀, fun ℓin ℓ hL hℓ hsq m r ε₀ εf e hm hm' hr hr' hε₀ hε₀' hεf hεf' he => ?_⟩
  have hL1 : 1 ≤ ℓin := hL₀.trans hL
  have hpos : 0 < ℓin := by linarith
  have habs := h ℓin ℓ hL hℓ hsq
  have hprod : ℓin ^ (0.0015 : ℝ) * ℓin ^ (0.001 : ℝ) * ℓin ^ (-0.018 : ℝ) = ℓin ^ (-0.0155 : ℝ) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    norm_num
  have h3 : ℓin ^ (-0.018 : ℝ) ≤ ℓin ^ (-0.0155 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h1 : m * r ≤ ℓin ^ (0.0015 : ℝ) * ℓin ^ (0.001 : ℝ) := mul_le_mul hm' hr' hr (by positivity)
  have h2 : ε₀ + εf ≤ 2 * ℓin ^ (-0.018 : ℝ) := by linarith
  have key : C₂ * m * r * (ε₀ + εf) + C₂ * e * εf ≤ 3 * C₂ * ℓin ^ (-0.0155 : ℝ) := by
    calc C₂ * m * r * (ε₀ + εf) + C₂ * e * εf = C₂ * ((m * r) * (ε₀ + εf)) + C₂ * (e * εf) := by ring
      _ ≤ C₂ * ((ℓin ^ (0.0015 : ℝ) * ℓin ^ (0.001 : ℝ)) * (2 * ℓin ^ (-0.018 : ℝ))) + C₂ * ℓin ^ (-0.018 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hC₂)
            (mul_le_mul_of_nonneg_left he hC₂)
      _ = 2 * C₂ * ℓin ^ (-0.0155 : ℝ) + C₂ * ℓin ^ (-0.018 : ℝ) := by rw [← hprod]; ring
      _ ≤ 3 * C₂ * ℓin ^ (-0.0155 : ℝ) := by nlinarith
  have hK : (0 : ℝ) < kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL1
  have hCf0 : 0 < Cf := by linarith
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hK] at habs
  calc (C₂ * m * r * (ε₀ + εf) + C₂ * e * εf) * (3 * Cf * kCorr ℓ ℓin)
      ≤ (3 * C₂ * ℓin ^ (-0.0155 : ℝ)) * (3 * Cf * kCorr ℓ ℓin) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = 9 * C₂ * Cf * ℓin ^ (-0.0155 : ℝ) * kCorr ℓ ℓin := by ring
    _ ≤ ℓin ^ (-0.014 : ℝ) := habs

end QD.M8Distances
