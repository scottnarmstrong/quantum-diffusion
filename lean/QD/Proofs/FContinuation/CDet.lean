module

public import QD.Proofs.FContinuation.CComp

/-!
# Proposition 11.5, part (c): the displaced coefficients at one time

Source: (Step 3). At one time, with `h₀ ≤ h ≤ 2h₀`, the noise coefficients `N_ι` and the root
contributions `Ψ_b` to the drift satisfy the bound of (11.12)
`‖∑ N_ι^* N_ι‖ + ‖∑ N_ι N_ι^*‖ + h²‖∑_b Ψ_b‖ ≤ K h⁶` and the localization of Lemma 11.3. Split the displacement
`h^{-202} Z^{[200eᵢ]}` into the part cut off at `r` and the complementary part (`displace_split`): the cut-off part is bounded by
`M7aFourierCutoffClaim` (`cut_bounds`), the complementary part by Schur's test (`comp_family_bound`, and `comp_root_bound` for
the
sum over the roots), which is at most `1` when the tails are small. This gives the variance of the displaced noise and the norm
of the displaced drift (`det_bounds`).
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.FamilyVariance

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma compPart_sum {χ : (Fin 3 → ℝ) → ℝ} {r h : ℝ} {i : Fin 3} {κ : Type*} (s : Finset κ)
    (Z : κ → Matrix Λ Λ ℂ) : compPart χ r h i (∑ b ∈ s, Z b) = ∑ b ∈ s, compPart χ r h i (Z b) := by
  ext x y
  simp only [compPart, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

/-- All rows over the roots: `∑_b ∑_y e ≤ K_χ (4 a₁ (2k + 1)⁶ + 4 a₂ |Λ|²)`. -/
lemma sum_compBound_roots {Kχ n₂ ε₁ ε₂ L h : ℝ} (hK0 : 0 ≤ Kχ) (ha₁ : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁)
    (ha₂ : 0 ≤ (L / h) ^ 200 * ε₂) (k : ℕ) (x : Λ) :
    ∑ b : Root Λ, ∑ y : Λ, compBound Kχ n₂ ε₁ ε₂ L h k (Root.site b) x y ≤
      Kχ * (4 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * k + 1) ^ 6 + 4 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) := by
  set a₁ := (2 * n₂ / h) ^ 200 * ε₁
  set a₂ := (L / h) ^ 200 * ε₂
  have hpt : ∀ b : Root Λ, ∑ y : Λ, compBound Kχ n₂ ε₁ ε₂ L h k (Root.site b) x y ≤
      Kχ * (a₁ * (2 * k + 1) ^ 3 * (if supDist (Root.site b).1 x.1 ≤ k then (1 : ℝ) else 0) + a₂ * Λ.card) := by
    intro b
    by_cases hx : supDist x.1 (Root.site b).1 ≤ k
    · have hx' : supDist (Root.site b).1 x.1 ≤ k := by rwa [QD.Lib.SupDist.supDist_comm]
      simp only [hx', ↓reduceIte, mul_one]
      exact sum_compBound_one hK0 ha₁ ha₂ k _ x
    · have hx' : ¬ supDist (Root.site b).1 x.1 ≤ k := by rwa [QD.Lib.SupDist.supDist_comm]
      simp only [hx', ↓reduceIte, mul_zero, zero_add]
      unfold compBound
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hK0
      have hc : ∀ y : Λ, ¬ (supDist x.1 (Root.site b).1 ≤ k ∧ supDist y.1 (Root.site b).1 ≤ k) :=
        fun y h => hx h.1
      simp only [hc, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
  refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ∑ b : Root Λ, (if supDist (Root.site b).1 x.1 ≤ k then (1 : ℝ) else 0) ≤ 4 * (2 * k + 1) ^ 3 := by
    have h2 := QD.Lib.RootSites.sum_root_site_le (Λ := Λ) (fun u => if supDist u.1 x.1 ≤ k then (1 : ℝ) else 0)
      fun _ => by split_ifs <;> norm_num
    have h3 := sum_near_le (Λ := Λ) x.1 k
    linarith
  have h2 : (Fintype.card (Root Λ) : ℝ) ≤ 4 * Λ.card := by
    have h := QD.Lib.RootSites.sum_root_site_le (Λ := Λ) (fun _ => (1 : ℝ)) fun _ => zero_le_one
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe] at h
    exact h
  have hc : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
  have hk3 : (0 : ℝ) ≤ (2 * k + 1) ^ 3 := by positivity
  calc a₁ * (2 * k + 1) ^ 3 * ∑ b : Root Λ, (if supDist (Root.site b).1 x.1 ≤ k then (1 : ℝ) else 0) +
        (Fintype.card (Root Λ) : ℝ) * (a₂ * Λ.card)
      ≤ a₁ * (2 * k + 1) ^ 3 * (4 * (2 * k + 1) ^ 3) + 4 * Λ.card * (a₂ * Λ.card) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha₁ hk3))
          (mul_le_mul_of_nonneg_right h2 (mul_nonneg ha₂ hc))
    _ = _ := by ring

/-- **The complementary part of the summed drift**, by Schur's test. -/
theorem comp_root_bound {χ : (Fin 3 → ℝ) → ℝ} (hχ1 : ∀ v, ‖v‖ ≤ 1 → χ v = 1) {Kχ : ℝ}
    (hK : ∀ v, |1 - χ v| ≤ Kχ) {r h n₁ n₂ ε₁ ε₂ L : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : 2 * n₁ ≤ r) (hn₂ : 0 ≤ n₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hL0 : 0 ≤ L) (hL : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ L) (i : Fin 3)
    (Ψ : Root Λ → Matrix Λ Λ ℂ)
    (hloc : ∀ b, ∀ x y : Λ,
      ((n₁ < (supDist x.1 (Root.site b).1 : ℝ) ∨ n₁ < (supDist y.1 (Root.site b).1 : ℝ)) → ‖Ψ b x y‖ ≤ ε₁) ∧
      ((n₂ < (supDist x.1 (Root.site b).1 : ℝ) ∨ n₂ < (supDist y.1 (Root.site b).1 : ℝ)) → ‖Ψ b x y‖ ≤ ε₂)) :
    ‖compPart χ r h i (∑ b, Ψ b)‖ ≤
      Kχ * (4 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * ⌊n₂⌋₊ + 1) ^ 6 + 4 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) := by
  classical
  have hK0 : 0 ≤ Kχ := (abs_nonneg _).trans (hK 0)
  have ha₁ : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁ :=
    mul_nonneg (pow_nonneg (div_nonneg (by linarith) hh.le) _) hε₁
  have ha₂ : 0 ≤ (L / h) ^ 200 * ε₂ := mul_nonneg (pow_nonneg (div_nonneg hL0 hh.le) _) hε₂
  set e : Root Λ → Λ → Λ → ℝ := fun b x y => compBound Kχ n₂ ε₁ ε₂ L h ⌊n₂⌋₊ (Root.site b) x y with he_def
  have hsymm : ∀ b x y, e b x y = e b y x := fun b x y => by
    simp only [he_def, compBound, and_comm]
  have hent : ∀ x y, ‖compPart χ r h i (∑ b, Ψ b) x y‖ ≤ ∑ b, e b x y := by
    intro x y
    rw [compPart_sum, Matrix.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
      comp_entry_le hχ1 hK hh hr0 hr hn₂ hε₁ hL i (Ψ b) (Root.site b) (hloc b) x y)
  have hrow : ∀ x, ∑ b, ∑ y, e b x y ≤
      Kχ * (4 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * ⌊n₂⌋₊ + 1) ^ 6 + 4 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) :=
    fun x => sum_compBound_roots hK0 ha₁ ha₂ ⌊n₂⌋₊ x
  have h0 : 0 ≤ Kχ * (4 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * ⌊n₂⌋₊ + 1) ^ 6 +
      4 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) :=
    mul_nonneg hK0 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha₁) (pow_nonneg (by positivity) 6))
      (mul_nonneg (mul_nonneg (by norm_num) ha₂) (pow_nonneg (Nat.cast_nonneg _) 2)))
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ h0 (fun x => ?_) fun y => ?_
  · calc ∑ y, ‖compPart χ r h i (∑ b, Ψ b) x y‖ ≤ ∑ y, ∑ b, e b x y := Finset.sum_le_sum fun y _ => hent x y
      _ = ∑ b, ∑ y, e b x y := Finset.sum_comm
      _ ≤ _ := hrow x
  · calc ∑ x, ‖compPart χ r h i (∑ b, Ψ b) x y‖ ≤ ∑ x, ∑ b, e b x y := Finset.sum_le_sum fun x _ => hent x y
      _ = ∑ b, ∑ x, e b y x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => hsymm b x y
      _ ≤ _ := hrow y

lemma inv_sq_mul_cube {h : ℝ} (hh : h ≠ 0) (Q a : ℝ) : (h ^ 2)⁻¹ * (Q * (a * h ^ 3)) = Q * a * h := by
  field_simp

lemma inv_sq_mul_four {h : ℝ} (hh : h ≠ 0) (Q a : ℝ) : (h ^ 2)⁻¹ * (Q * (a * h ^ 4)) = Q * a * h ^ 2 := by
  field_simp

/-- The tails: the two factors of Schur's bound for the family, and the bound for the roots, are at most `1`. -/
lemma tails_le {a₁ a₂ b₁ b₂ k c m : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hk : 1 ≤ k)
    (hc : 0 ≤ c) (hcc : c ≤ c ^ 2) (hm : 4 ≤ m) (hs : m * (b₁ * k ^ 6 + b₂ * c ^ 2) ≤ 1) :
    1 * (m * a₁ * k ^ 6 + m * a₂ * c ^ 2) * (1 * (a₁ * k ^ 3 + a₂ * c)) ≤ 1 ∧
      1 * (4 * a₁ * k ^ 6 + 4 * a₂ * c ^ 2) ≤ 1 := by
  have hk3 : k ^ 3 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hk0 : 0 ≤ k ^ 3 := pow_nonneg (by linarith) 3
  have hk6 : 0 ≤ k ^ 6 := pow_nonneg (by linarith) 6
  have hc2 : 0 ≤ c ^ 2 := pow_nonneg hc 2
  have hT : a₁ * k ^ 6 + a₂ * c ^ 2 ≤ b₁ * k ^ 6 + b₂ * c ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_right h₁ hk6) (mul_le_mul_of_nonneg_right h₂ hc2)
  have hT0 : 0 ≤ a₁ * k ^ 6 + a₂ * c ^ 2 := add_nonneg (mul_nonneg ha₁ hk6) (mul_nonneg ha₂ hc2)
  have hmT : m * (a₁ * k ^ 6 + a₂ * c ^ 2) ≤ 1 := (mul_le_mul_of_nonneg_left hT (by linarith)).trans hs
  have hf2 : a₁ * k ^ 3 + a₂ * c ≤ a₁ * k ^ 6 + a₂ * c ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hk3 ha₁) (mul_le_mul_of_nonneg_left hcc ha₂)
  have hT1 : a₁ * k ^ 6 + a₂ * c ^ 2 ≤ 1 := by nlinarith
  have hf20 : 0 ≤ a₁ * k ^ 3 + a₂ * c := add_nonneg (mul_nonneg ha₁ hk0) (mul_nonneg ha₂ hc)
  constructor
  · have e : 1 * (m * a₁ * k ^ 6 + m * a₂ * c ^ 2) * (1 * (a₁ * k ^ 3 + a₂ * c)) =
        (m * (a₁ * k ^ 6 + a₂ * c ^ 2)) * (a₁ * k ^ 3 + a₂ * c) := by ring
    rw [e]
    calc _ ≤ 1 * 1 := mul_le_mul hmT (hf2.trans hT1) hf20 zero_le_one
      _ = 1 := one_mul 1
  · nlinarith

lemma familyVariance_nonneg' {κ m n : Type*} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : κ → Matrix m n ℂ) : 0 ≤ familyVariance B :=
  le_max_of_le_left (norm_nonneg _)

/-- **The displaced coefficients at one time.** With the bound of (11.12) and the localization of
Lemma 11.3, the variance of the displaced noise is at most `(2C (r/h₀)^{200} √K h₀ + 1)²` and the displaced drift is
at most `4C (r/h₀)^{200} K h₀² + 1`, when the tails are small. -/
theorem det_bounds (hF : QD.M7aFourierCutoffClaim.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (i : Fin 3) {h h₀ r K n₁ n₂ ε₁ ε₂ L : ℝ},
      1 ≤ h₀ → h₀ ≤ h → h ≤ 2 * h₀ → 0 < r → 2 * n₁ ≤ r → 0 ≤ n₂ → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ L →
      (∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ L) → 0 ≤ K → 1 ≤ M →
      12 * (M : ℝ) ^ 2 * ((2 * n₂ / h₀) ^ 200 * ε₁ * (2 * ⌊n₂⌋₊ + 1) ^ 6 + (L / h₀) ^ 200 * ε₂ * Λ.card ^ 2) ≤ 1 →
      ∀ (N : CubeDirection Λ M → Matrix Λ Λ ℂ) (Ψ : Root Λ → Matrix Λ Λ ℂ),
      matOpNorm (∑ ι, (N ι)ᴴ * N ι) + matOpNorm (∑ ι, N ι * (N ι)ᴴ) + h ^ 2 * matOpNorm (∑ b, Ψ b) ≤ K * h ^ 6 →
      (∀ ι, ∀ x y : Λ,
        ((n₁ < (supDist x.1 (Root.site ι.root).1 : ℝ) ∨ n₁ < (supDist y.1 (Root.site ι.root).1 : ℝ)) →
          ‖N ι x y‖ ≤ ε₁) ∧
        ((n₂ < (supDist x.1 (Root.site ι.root).1 : ℝ) ∨ n₂ < (supDist y.1 (Root.site ι.root).1 : ℝ)) →
          ‖N ι x y‖ ≤ ε₂)) →
      (∀ b, ∀ x y : Λ,
        ((n₁ < (supDist x.1 (Root.site b).1 : ℝ) ∨ n₁ < (supDist y.1 (Root.site b).1 : ℝ)) → ‖Ψ b x y‖ ≤ ε₁) ∧
        ((n₂ < (supDist x.1 (Root.site b).1 : ℝ) ∨ n₂ < (supDist y.1 (Root.site b).1 : ℝ)) → ‖Ψ b x y‖ ≤ ε₂)) →
      familyVariance (fun ι => (((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (N ι)) ≤
          (2 * C * (r / h₀) ^ 200 * √K * h₀ + 1) ^ 2 ∧
        ‖(((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (∑ b, Ψ b)‖ ≤
          4 * C * (r / h₀) ^ 200 * K * h₀ ^ 2 + 1 := by
  classical
  obtain ⟨χ, hχ, hK⟩ := exists_cubeCutoff
  choose Cs hCs hb using fun i => cut_bounds hF hχ i
  refine ⟨∑ i, Cs i, Finset.sum_pos (fun i _ => hCs i) Finset.univ_nonempty, ?_⟩
  intro Λ M i h h₀ r K n₁ n₂ ε₁ ε₂ L h₀1 hh₀ hh2 hr0 hr hn₂ hε₁ hε₂ hL0 hL hK0 hM hsmall N Ψ hcoef hlocN hlocΨ
  have hCi : Cs i ≤ ∑ i, Cs i := Finset.single_le_sum (fun j _ => (hCs j).le) (Finset.mem_univ i)
  have hh : 0 < h := by linarith
  have hh0 : 0 < h₀ := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hχ1 := hχ.2.1
  -- the tails
  have hc : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
  have hcc : (Λ.card : ℝ) ≤ Λ.card ^ 2 := by
    rcases Nat.eq_zero_or_pos Λ.card with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Λ.card := by exact_mod_cast h0
      exact le_self_pow₀ this (by norm_num)
  have hk1 : (1 : ℝ) ≤ 2 * (⌊n₂⌋₊ : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌊n₂⌋₊ : (0 : ℝ) ≤ ⌊n₂⌋₊)]
  have hM4 : (4 : ℝ) ≤ 12 * M ^ 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith [one_le_pow₀ (n := 2) this]
  have hA₁ : (2 * n₂ / h) ^ 200 * ε₁ ≤ (2 * n₂ / h₀) ^ 200 * ε₁ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (by linarith) hh.le)
      (div_le_div_of_nonneg_left (by linarith) hh0 hh₀) _) hε₁
  have hA₂ : (L / h) ^ 200 * ε₂ ≤ (L / h₀) ^ 200 * ε₂ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hL0 hh.le)
      (div_le_div_of_nonneg_left hL0 hh0 hh₀) _) hε₂
  have hA₁0 : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁ := mul_nonneg (pow_nonneg (div_nonneg (by linarith) hh.le) _) hε₁
  have hA₂0 : 0 ≤ (L / h) ^ 200 * ε₂ := mul_nonneg (pow_nonneg (div_nonneg hL0 hh.le) _) hε₂
  have hcf := comp_family_bound hχ1 hK hh hr0 hr hn₂ hε₁ hε₂ hL0 hL i N hlocN
  have hcr := comp_root_bound hχ1 hK hh hr0 hr hn₂ hε₁ hε₂ hL0 hL i Ψ hlocΨ
  have hsm : 12 * (M : ℝ) ^ 2 * ((2 * n₂ / h₀) ^ 200 * ε₁ * (2 * ⌊n₂⌋₊ + 1) ^ 6 +
      (L / h₀) ^ 200 * ε₂ * Λ.card ^ 2) ≤ 1 := hsmall
  generalize (2 * n₂ / h) ^ 200 * ε₁ = a₁ at hcf hcr hA₁ hA₁0
  generalize (L / h) ^ 200 * ε₂ = a₂ at hcf hcr hA₂ hA₂0
  generalize (2 * n₂ / h₀) ^ 200 * ε₁ = b₁ at hA₁ hsm
  generalize (L / h₀) ^ 200 * ε₂ = b₂ at hA₂ hsm
  generalize 2 * (⌊n₂⌋₊ : ℝ) + 1 = k at hcf hcr hk1 hsm
  generalize (Λ.card : ℝ) = c at hcf hcr hc hcc hsm
  generalize 12 * (M : ℝ) ^ 2 = m at hcf hM4 hsm
  obtain ⟨ht1, ht2⟩ := tails_le hA₁0 hA₂0 hA₁ hA₂ hk1 hc hcc hM4 hsm
  have hQ₁ : familyVariance (fun ι => compPart χ r h i (N ι)) ≤ 1 := hcf.trans ht1
  have hQ₂ : ‖compPart χ r h i (∑ b, Ψ b)‖ ≤ 1 := hcr.trans ht2
  -- the coefficients
  have hn1 : matOpNorm (∑ ι, (N ι)ᴴ * N ι) ≤ K * h ^ 6 := by
    have := norm_nonneg (∑ ι, N ι * (N ι)ᴴ)
    have := norm_nonneg (∑ b, Ψ b)
    change ‖∑ ι, (N ι)ᴴ * N ι‖ + ‖∑ ι, N ι * (N ι)ᴴ‖ + h ^ 2 * ‖∑ b, Ψ b‖ ≤ K * h ^ 6 at hcoef
    change ‖∑ ι, (N ι)ᴴ * N ι‖ ≤ K * h ^ 6
    linarith [mul_nonneg (sq_nonneg h) (norm_nonneg (∑ b, Ψ b))]
  have hn2 : matOpNorm (∑ ι, N ι * (N ι)ᴴ) ≤ K * h ^ 6 := by
    have := norm_nonneg (∑ ι, (N ι)ᴴ * N ι)
    have := norm_nonneg (∑ b, Ψ b)
    change ‖∑ ι, (N ι)ᴴ * N ι‖ + ‖∑ ι, N ι * (N ι)ᴴ‖ + h ^ 2 * ‖∑ b, Ψ b‖ ≤ K * h ^ 6 at hcoef
    change ‖∑ ι, N ι * (N ι)ᴴ‖ ≤ K * h ^ 6
    linarith [mul_nonneg (sq_nonneg h) (norm_nonneg (∑ b, Ψ b))]
  have hΥ : ‖∑ b, Ψ b‖ ≤ K * h ^ 4 := by
    have := norm_nonneg (∑ ι, (N ι)ᴴ * N ι)
    have := norm_nonneg (∑ ι, N ι * (N ι)ᴴ)
    change ‖∑ ι, (N ι)ᴴ * N ι‖ + ‖∑ ι, N ι * (N ι)ᴴ‖ + h ^ 2 * ‖∑ b, Ψ b‖ ≤ K * h ^ 6 at hcoef
    have h2 : h ^ 2 * ‖∑ b, Ψ b‖ ≤ h ^ 2 * (K * h ^ 4) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hVN : √(familyVariance N) ≤ √K * h ^ 3 := by
    have : familyVariance N ≤ K * h ^ 6 := max_le hn2 hn1
    calc √(familyVariance N) ≤ √(K * h ^ 6) := Real.sqrt_le_sqrt this
      _ = √K * h ^ 3 := by
          rw [Real.sqrt_mul hK0, show h ^ 6 = (h ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hrh : (r / h) ^ 200 ≤ (r / h₀) ^ 200 :=
    pow_le_pow_left₀ (div_nonneg hr0.le hh.le) (div_le_div_of_nonneg_left hr0.le hh0 hh₀) _
  have hrh0 : 0 ≤ (r / h) ^ 200 := pow_nonneg (div_nonneg hr0.le hh.le) _
  have hrh₀0 : 0 ≤ (r / h₀) ^ 200 := pow_nonneg (div_nonneg hr0.le hh0.le) _
  have hinv : (h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hh1)
  have hinv0 : 0 ≤ (h ^ 2)⁻¹ := by positivity
  have hCsum0 : 0 ≤ ∑ i, Cs i := le_trans (hCs i).le hCi
  have hQ0 : 0 ≤ (∑ i, Cs i) * (r / h₀) ^ 200 := mul_nonneg hCsum0 hrh₀0
  constructor
  · -- the variance of the displaced noise
    have e : (fun ι => (((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (N ι)) =
        fun ι => (((h ^ 2)⁻¹ : ℝ) : ℂ) • (cutPart χ r h i (N ι) + compPart χ r h i (N ι)) :=
      funext fun ι => displace_split χ i (N ι)
    rw [e]
    have hs := sqrt_familyVariance_smul_add_le ((h ^ 2)⁻¹) (fun ι => cutPart χ r h i (N ι))
      (fun ι => compPart χ r h i (N ι))
    have hcut := ((hb i) Λ r h hr0 hh).2 (CubeDirection Λ M) N
    have hcomp : √(familyVariance fun ι => compPart χ r h i (N ι)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hQ₁
    rw [abs_of_nonneg hinv0] at hs
    have hbound : √(familyVariance fun ι => (((h ^ 2)⁻¹ : ℝ) : ℂ) •
        (cutPart χ r h i (N ι) + compPart χ r h i (N ι))) ≤ 2 * (∑ i, Cs i) * (r / h₀) ^ 200 * √K * h₀ + 1 := by
      refine hs.trans ?_
      have h1 : √(familyVariance fun ι => cutPart χ r h i (N ι)) ≤ (∑ i, Cs i) * (r / h₀) ^ 200 * (√K * h ^ 3) :=
        hcut.trans (mul_le_mul (mul_le_mul hCi hrh hrh0 hCsum0) hVN (Real.sqrt_nonneg _) hQ0)
      have e2 : (h ^ 2)⁻¹ * ((∑ i, Cs i) * (r / h₀) ^ 200 * (√K * h ^ 3)) =
          (∑ i, Cs i) * (r / h₀) ^ 200 * √K * h := inv_sq_mul_cube hh.ne' _ _
      have h3 : (∑ i, Cs i) * (r / h₀) ^ 200 * √K * h ≤ (∑ i, Cs i) * (r / h₀) ^ 200 * √K * (2 * h₀) :=
        mul_le_mul_of_nonneg_left hh2 (mul_nonneg hQ0 (Real.sqrt_nonneg K))
      calc (h ^ 2)⁻¹ * (√(familyVariance fun ι => cutPart χ r h i (N ι)) +
            √(familyVariance fun ι => compPart χ r h i (N ι)))
          ≤ (h ^ 2)⁻¹ * ((∑ i, Cs i) * (r / h₀) ^ 200 * (√K * h ^ 3) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 hcomp) hinv0
        _ = (∑ i, Cs i) * (r / h₀) ^ 200 * √K * h + (h ^ 2)⁻¹ := by rw [mul_add, e2, mul_one]
        _ ≤ 2 * (∑ i, Cs i) * (r / h₀) ^ 200 * √K * h₀ + 1 := by linarith
    have hv0 := familyVariance_nonneg' (fun ι => (((h ^ 2)⁻¹ : ℝ) : ℂ) •
        (cutPart χ r h i (N ι) + compPart χ r h i (N ι)))
    calc _ = √(familyVariance fun ι => (((h ^ 2)⁻¹ : ℝ) : ℂ) •
          (cutPart χ r h i (N ι) + compPart χ r h i (N ι))) ^ 2 := (Real.sq_sqrt hv0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  · -- the displaced drift
    rw [displace_split χ i (∑ b, Ψ b), norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv0]
    have hcut := ((hb i) Λ r h hr0 hh).1 (∑ b, Ψ b)
    have h1 : ‖cutPart χ r h i (∑ b, Ψ b)‖ ≤ (∑ i, Cs i) * (r / h₀) ^ 200 * (K * h ^ 4) :=
      hcut.trans (mul_le_mul (mul_le_mul hCi hrh hrh0 hCsum0) hΥ (norm_nonneg _) hQ0)
    have e2 : (h ^ 2)⁻¹ * ((∑ i, Cs i) * (r / h₀) ^ 200 * (K * h ^ 4)) =
        (∑ i, Cs i) * (r / h₀) ^ 200 * K * h ^ 2 := inv_sq_mul_four hh.ne' _ _
    have h3 : (∑ i, Cs i) * (r / h₀) ^ 200 * K * h ^ 2 ≤ (∑ i, Cs i) * (r / h₀) ^ 200 * K * (4 * h₀ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hQ0 hK0)
      calc h ^ 2 ≤ (2 * h₀) ^ 2 := pow_le_pow_left₀ hh.le hh2 2
        _ = 4 * h₀ ^ 2 := by ring
    calc (h ^ 2)⁻¹ * ‖cutPart χ r h i (∑ b, Ψ b) + compPart χ r h i (∑ b, Ψ b)‖
        ≤ (h ^ 2)⁻¹ * ((∑ i, Cs i) * (r / h₀) ^ 200 * (K * h ^ 4) + 1) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 hQ₂)) hinv0
      _ = (∑ i, Cs i) * (r / h₀) ^ 200 * K * h ^ 2 + (h ^ 2)⁻¹ := by rw [mul_add, e2, mul_one]
      _ ≤ 4 * (∑ i, Cs i) * (r / h₀) ^ 200 * K * h₀ ^ 2 + 1 := by linarith

end QD.FContinuation
