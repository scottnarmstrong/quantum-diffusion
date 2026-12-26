module

public import QD.Proofs.M8Tail.Step3Far
public import QD.Proofs.M8Tail.Step3Prof
public import QD.Proofs.M8Tail.Step2Set

/-!
# Step 3 for the data before the first correction, in either orientation (proof of Lemma 13.9)

"The profile gives a Euclidean row norm of `X_{s₀}/h(s₀)²` at most `C_{q_in}R²h(s₀)^{-3/2}` by summing its square. Its row mass
outside `r'/2` is at most `C_{q_in}R²(1 + r'/ℓ_in)^{2-q_in}` by summing the profile squared."

* `profile_comm`: the profile is symmetric;
* `profile_row_far`, `profile_row_nv`: a matrix with `|X_{xx'}| ≤ R²p(x, x')²` has entries `≤ R²(1 + r/K)^{-q}` beyond `r` and
  rows of Euclidean norm `≤ R²√(54K)` (`K = C_pr qJ`, `sum_profile_four_le`);
* **`step3_far_set`**: `step3_far_at` for `X = 𝒳(G, G^*)` of an upper solution `g` of a Hermitian `H` at `s₀` whose resolvent
  has the crude bounds with constant `R` (profile of order `q`, length `J`), orientation `o` (`o = true` through
  `continuation_transpose`), `δ = s' - s₀`, `τ₁ = 1 - s₀`, `η = Im z`, `w = Im g ∈ [R⁻¹, R]`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma profile_comm (Cpr q J : ℝ) (x y : Fin 3 → ℤ) : profile Cpr q J x y = profile Cpr q J y x := by
  unfold profile
  rw [QD.Lib.SupDist.supDist_comm x y]

/-- Entries `≤ R²(1 + r/K)^{-q}` beyond `r` from `|X_{xx'}| ≤ R²p(x, x')²`. -/
lemma profile_row_far {X : Matrix Λ Λ ℂ} {R Cpr q J : ℝ}
    (hent : ∀ x x' : Λ, ‖X x x'‖ ≤ R ^ 2 * profile Cpr q J x.1 x'.1 ^ 2) (hK : 0 < Cpr * q * J) (hq : 0 ≤ q)
    (y : Λ) (r : ℕ) (x : Λ) (h : r < supDist x.1 y.1) :
    ‖X y x‖ ≤ R ^ 2 * (1 + r / (Cpr * q * J)) ^ (-q) := by
  refine (hent y x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
  rw [profile_comm]
  exact profile_sq_far_le hK hq (Nat.cast_nonneg r) (by exact_mod_cast h)

/-- Rows of Euclidean norm `≤ R²√(54K)` from `|X_{xx'}| ≤ R²p(x, x')²`. -/
lemma profile_row_nv {X : Matrix Λ Λ ℂ} {R Cpr q J : ℝ}
    (hent : ∀ x x' : Λ, ‖X x x'‖ ≤ R ^ 2 * profile Cpr q J x.1 x'.1 ^ 2) (hK : 1 ≤ Cpr * q * J) (hq : 1 ≤ q)
    (y : Λ) : nv (X y) ≤ R ^ 2 * Real.sqrt (54 * (Cpr * q * J)) := by
  rw [nv_eq_sqrt, ← Real.sqrt_sq (sq_nonneg R), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ x : Λ, ‖X y x‖ ^ 2 ≤ (R ^ 2) ^ 2 * profile Cpr q J x.1 y.1 ^ 4 := fun x => by
    have h := hent y x
    rw [profile_comm] at h
    calc ‖X y x‖ ^ 2 ≤ (R ^ 2 * profile Cpr q J x.1 y.1 ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  have h2 : ∑ x : Λ, profile Cpr q J x.1 y.1 ^ 4 ≤ 54 * (Cpr * q * J) := by
    rw [Finset.sum_coe_sort Λ (fun x => profile Cpr q J x y.1 ^ 4)]
    exact sum_profile_four_le hK hq Λ y.1
  calc ∑ x, ‖X y x‖ ^ 2 ≤ ∑ x : Λ, (R ^ 2) ^ 2 * profile Cpr q J x.1 y.1 ^ 4 := Finset.sum_le_sum fun x _ => h1 x
    _ = (R ^ 2) ^ 2 * ∑ x : Λ, profile Cpr q J x.1 y.1 ^ 4 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **Step 3 for the data before the correction** in the orientation `o`. -/
theorem step3_far_set {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {lo hi : Fin 3 → ℤ}
    (hΛ : Λ = box lo hi) (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {s₀ s' : ℝ} (hs₀ : 0 ≤ s₀) (hss : s₀ ≤ s') (hs' : s' < 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H (walkMatrix cf Λ) s₀ z g) {Cpr q J R : ℝ} (hR : 1 ≤ R)
    (hcr : CrudeBoundsCore Cpr q J R H (shiftedResolvent H (walkMatrix cf Λ) s₀ z g)) (hK : 1 ≤ Cpr * q * J)
    (hq : 1 ≤ q) (y : Λ) {r ρ Nm : ℕ} (hρ : 1 ≤ ρ) (ha : 2 * (r + 1) ≤ ρ) (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm)
    {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * continuation (walkMatrix cf Λ) (s' - s₀)
          (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₀ z g) (shiftedResolvent H (walkMatrix cf Λ) s₀ z g)ᴴ) *
          Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - s') z.im ^ 2 * (1 + d / heightLength (1 - s') z.im) ^ (-200 : ℤ) ∧
        ‖Matrix.diagonal (indicator Λ') * (continuation (walkMatrix cf Λ) (s' - s₀)
          (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₀ z g) (shiftedResolvent H (walkMatrix cf Λ) s₀ z g)ᴴ))ᵀ *
          Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - s') z.im ^ 2 * (1 + d / heightLength (1 - s') z.im) ^ (-200 : ℤ))
    (o : Bool) :
    wMass (orient o (continuation (walkMatrix cf Λ) (s' - s₀)
        (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₀ z g) (shiftedResolvent H (walkMatrix cf Λ) s₀ z g)ᴴ)))
        (fun _ => 1) y (farSet y.1 ρ) ≤
      Fintype.card Λ * (R ^ 2 * (1 + r / (Cpr * q * J)) ^ (-q)) +
        R ^ 4 / ((1 - s₀) - (s' - s₀) + z.im) * ((s' - s₀) * (Fintype.card Λ * (R ^ 2 * (1 + r / (Cpr * q * J)) ^ (-q)))) +
        Cs * heightLength (1 - s') z.im ^ 2 * ((s' - s₀) * (R ^ 2 * Real.sqrt (54 * (Cpr * q * J)))) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * heightLength (1 - s') z.im / ρ) ^ 200)) := by
  set S := walkMatrix cf Λ with hSdef
  set G := shiftedResolvent H S s₀ z g with hG
  have hS : ∀ u x, 0 ≤ S u x := Walk.walkMatrix_nonneg hcf hdeg
  have hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1 := Walk.supDist_le_one_of_walkMatrix_ne_zero
  have hSrow : ∀ x, ∑ y, S x y = 1 := Walk.walkMatrix_row_sum
  obtain ⟨-, -, -, hSn, -⟩ := Walk.walkMatrix_facts (Λ := Λ) hcf hdeg
  have hSsymm : Sᵀ = S := Matrix.ext fun x y => Walk.walkMatrix_symm y x
  have hz : 0 < z.im := hg.1
  have hδ : 0 ≤ s' - s₀ := by linarith
  have hδτ : s' - s₀ < 1 - s₀ := by linarith
  have hh : 0 < heightLength (1 - s') z.im := Real.rpow_pos_of_pos (by linarith) _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hK0 : 0 < Cpr * q * J := by linarith
  -- the weight `Im g ∈ [R⁻¹, R] ⊆ [R⁻², R²]`
  have hRg : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2 := fun x => by
    have hb := im_siteTrace_bounds hM (G₀ := G) x (hcr.2.1 x).1 (hcr.2.1 x).2
    rw [← hg.2.1.2 x] at hb
    have h1 : (R ^ 2)⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 (by nlinarith)
    exact ⟨h1.trans hb.1, hb.2.trans (by nlinarith)⟩
  have hW := twoRes_mulVec_ward hM hH hS hs₀ (by linarith) hg
  have hWt := twoRes_transpose_mulVec_ward hM hH hS hs₀ (by linarith) hg
  rw [← hG] at hW hWt
  have hX := isNonneg_twoRes G
  have hent : ∀ x x' : Λ, ‖twoRes G Gᴴ x x'‖ ≤ R ^ 2 * profile Cpr q J x.1 x'.1 ^ 2 := fun x x' =>
    (twoRes_entry_le hM G x x' (hcr.2.2 x x')).trans_eq (mul_pow _ _ _)
  have hentT : ∀ x x' : Λ, ‖(twoRes G Gᴴ)ᵀ x x'‖ ≤ R ^ 2 * profile Cpr q J x.1 x'.1 ^ 2 := fun x x' => by
    rw [Matrix.transpose_apply, profile_comm]
    exact hent x' x
  have hc0 : 0 ≤ R ^ 2 * (1 + r / (Cpr * q * J)) ^ (-q) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  cases o with
  | false =>
    exact step3_far_at hΛ hS hSloc hSrow hSn hX hz hδ hδτ hR (fun x => (hRg x).1) (fun x => (hRg x).2) hW y hc0
      (profile_row_far hent hK0 (by linarith) y r) (profile_row_nv hent hK hq y) hρ ha hNm hCs hh
      (fun Λ' Λ'' h1 h2 h3 h4 d hd hsd => (hsep Λ' Λ'' h1 h2 h3 h4 d hd hsd).1)
  | true =>
    have hc : (0 : Λ → ℂ) ≤ fun _ => (z.im : ℂ) := fun _ => Complex.zero_le_real.2 hz.le
    have hvpos : ∀ x, 0 < (fun x => ((g x).im : ℂ)) x := fun x =>
      Complex.zero_lt_real.2 ((inv_pos.2 (by positivity)).trans_le (hRg x).1)
    obtain ⟨hU, -⟩ := continuation_pos hX hS hc hvpos hδ hδτ hW
    have hT : orient true (continuation S (s' - s₀) (twoRes G Gᴴ)) = continuation S (s' - s₀) (twoRes G Gᴴ)ᵀ := by
      simp only [orient, ↓reduceIte]
      exact continuation_transpose S hSsymm _ _ hU
    rw [hT]
    exact step3_far_at hΛ hS hSloc hSrow hSn (isNonneg_transpose hX) hz hδ hδτ hR (fun x => (hRg x).1)
      (fun x => (hRg x).2) hWt y hc0 (profile_row_far hentT hK0 (by linarith) y r) (profile_row_nv hentT hK hq y)
      hρ ha hNm hCs hh
      (fun Λ' Λ'' h1 h2 h3 h4 d hd hsd => by
        rw [← continuation_transpose S hSsymm _ _ hU]
        exact (hsep Λ' Λ'' h1 h2 h3 h4 d hd hsd).2)

end QD.M8Tail
