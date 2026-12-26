module

public import QD.Proofs.M8Tail.Step4Grid
public import QD.Lib.M8Shared
public import QD.Lib.M8Lengths
public import QD.Lib.PersistShared

/-!
# Step 4 of Lemma 13.9: the count of the tests

"There are only polynomially many mesh points, centers, lattice radii, parameters and rows."

The tests are indexed by a mesh point, a parameter `j ≤ j_fin`, a row `y ∈ Λ` and an orientation; each event has probability
`≤ ℓ_in^{-K}` with `K = 11C_vol + 302` (`RowBound`, `OscBound`), and the mesh has spacing `δ = ℓ_in^{-10C_vol-300}`.
* `count_le`: the arithmetic, `2·(N₁ + N₂ + 4)(J + 1)n·2·L^{-K} ≤ 128/L`;
* `card_tests_le`: the bound on `2·|tests|·ℓ_in^{-K}` in the setting, once `ℓ_in` is large;
* `exists_large`: `ℓ_in` is as large as needed for `M` large.
-/

@[expose] public section

namespace QD.M8Tail

/-- The arithmetic of the count. -/
lemma count_le {L Cvol ε : ℝ} {N₁ N₂ J n : ℕ} (hCvol : 0 < Cvol) (hL : 1 ≤ L)
    (hN₁ : (N₁ : ℝ) ≤ L ^ (10 * Cvol + 300) + 1) (hN₂ : (N₂ : ℝ) ≤ L ^ Cvol + 1) (hJ : (J : ℝ) + 1 ≤ 4 * L)
    (hn : (n : ℝ) ≤ L ^ Cvol) (hLε : 128 ≤ ε * L) :
    2 * (((N₁ + N₂ + 4) * (J + 1) * n * 2 : ℕ) : ℝ) * L ^ (-(11 * Cvol + 302)) ≤ ε := by
  have hL0 : 0 < L := by linarith
  set A := L ^ (10 * Cvol + 300) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow hL (by linarith)
  have hCA : L ^ Cvol ≤ A := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h1 : ((N₁ + N₂ + 4 : ℕ) : ℝ) ≤ 8 * A := by push_cast; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (((N₁ + N₂ + 4) * (J + 1) * n * 2 : ℕ) : ℝ) ≤ 8 * A * (4 * L) * L ^ Cvol * 2 := by
    have e : (((N₁ + N₂ + 4) * (J + 1) * n * 2 : ℕ) : ℝ) =
        ((N₁ + N₂ + 4 : ℕ) : ℝ) * ((J : ℝ) + 1) * n * 2 := by push_cast; ring
    rw [e]
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    have := mul_le_mul h1 hJ (by positivity) (by positivity)
    have := mul_le_mul this hn hn0 (by positivity)
    linarith
  have e : 8 * A * (4 * L) * L ^ Cvol * 2 * L ^ (-(11 * Cvol + 302)) = 64 * L⁻¹ := by
    rw [hA, show 8 * L ^ (10 * Cvol + 300) * (4 * L) * L ^ Cvol * 2 * L ^ (-(11 * Cvol + 302)) =
      64 * (L ^ (10 * Cvol + 300) * L ^ (1 : ℝ) * L ^ Cvol * L ^ (-(11 * Cvol + 302))) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_neg_one]
    congr 2
    ring
  have hK : 0 ≤ L ^ (-(11 * Cvol + 302)) := Real.rpow_nonneg hL0.le _
  have h3 := mul_le_mul_of_nonneg_right h2 hK
  rw [e] at h3
  have h4 : 128 * L⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  rw [mul_assoc]
  linarith

/-- **The count of the tests** in the setting: with `δ = ℓ_in^{-10C_vol-300}` and `K = 11C_vol + 302`,
`2·|mesh|(j_fin + 1)|Λ|·2·ℓ_in^{-K} ≤ ε` once `1 ≤ ℓ_in ≤ ℓ`, `ℓ² + n³ ≤ ℓ_in^{C_vol}`, `C_vol log ℓ_in ≤ ℓ_in` and
`128 ≤ εℓ_in`. -/
lemma card_tests_le {ℓ ℓin Cvol ε : ℝ} {Λ : Finset (Fin 3 → ℤ)} (hCvol : 0 < Cvol) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hΛ : IsCubeOfSide Λ (M8.sideLength ℓ)) (hord : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 ≤ ℓin ^ Cvol)
    (hlog : Cvol * Real.log ℓin ≤ ℓin) (hLε : 128 ≤ ε * ℓin) :
    2 * ((((meshSet ℓ ℓin (ℓin ^ (-(10 * Cvol + 300)))).card + 0) * (M8.jFin ℓ ℓin + 1) * Λ.card * 2 : ℕ) : ℝ) *
      ℓin ^ (-(11 * Cvol + 302)) ≤ ε := by
  have hL0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓ := hL.trans hLℓ
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by have : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
                                      linarith
  set δ := ℓin ^ (-(10 * Cvol + 300)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hL0 _
  -- the uniform points
  have hgap : M8.finTime ℓ - M8.startTime ℓin ≤ 1 := by
    have h1 : 0 ≤ ℓ ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h2 : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    unfold M8.finTime M8.startTime
    linarith
  have hN₁ : (⌈(M8.finTime ℓ - M8.startTime ℓin) / δ⌉₊ : ℝ) ≤ ℓin ^ (10 * Cvol + 300) + 1 := by
    have hd : (M8.finTime ℓ - M8.startTime ℓin) / δ ≤ ℓin ^ (10 * Cvol + 300) := by
      rw [div_le_iff₀ hδ0, hδ, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
      exact hgap
    rcases le_or_gt ((M8.finTime ℓ - M8.startTime ℓin) / δ) 0 with h0 | h0
    · rw [Nat.ceil_eq_zero.2 h0, Nat.cast_zero]
      positivity
    · linarith [Nat.ceil_lt_add_one h0.le]
  have hN₂ : (⌈ℓ⌉₊ : ℝ) ≤ ℓin ^ Cvol + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ℓ by linarith)
    nlinarith
  obtain ⟨hJ, -⟩ := QD.Lib.M8Shared.jFin_facts hL hCvol.le (by linarith) hℓ2
  have hJ' : (M8.jFin ℓ ℓin : ℝ) + 1 ≤ 4 * ℓin := by linarith
  have hn : ((Λ.card : ℕ) : ℝ) ≤ ℓin ^ Cvol := by
    rw [QD.Lib.PersistShared.card_cube hΛ, Nat.cast_pow]
    have := sq_nonneg ℓ
    linarith
  have hc := count_le hCvol hL hN₁ hN₂ hJ' hn hLε
  have hm := card_meshSet_le ℓ ℓin δ
  refine le_trans ?_ hc
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) (Real.rpow_nonneg hL0.le _)
  exact_mod_cast Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- `ℓ_in` is as large as needed once `M` is large. -/
lemma exists_large {p : ℝ → Prop} (hp : ∀ᶠ L in Filter.atTop, p L) :
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ b₁ b₂ cbox Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → p (M8.ellIn M Θ) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hp
  have hr : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hr).eventually_ge_atTop L₀)
  refine ⟨max N 1, fun M hM b₁ b₂ cbox Θ ℓ hset => hL₀ _ ?_⟩
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  exact (hN _ ((le_max_left _ _).trans hM)).trans (QD.Lib.M8Lengths.ellIn_bounds hM1 hset).1

end QD.M8Tail
