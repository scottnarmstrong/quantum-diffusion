module

public import QD.Statements.M2.M2Localization
public import QD.Lib.MatrixNorms
public import QD.Lib.ZeroSums

/-!
# Proposition 11.5, Step 2: the relative norm of a sum of box increments

Deterministic part. An anchored part has zero sums (`hasZeroSums_anchoredPart`) and norm at
most `4 ∑ |entries|` (`norm_anchoredPart_le`: "each summand in (6.27) has norm at most twice the modulus of its
coefficient", here with the cruder `4`). For a family `Y_k` with zero sums, enlargements `U₁ ⊆ U₂` with `|U₂ k| ≤ V`, entries at
most `ε₁` in `(U₂ × U₂) ∖ (U₁ × U₁)` and at most `ε₂` off `U₂ × U₂`, and a bound `‖Z‖_ℰ ≤ K_g ‖Z‖` for matrices with zero sums
(the cube gap), Proposition 6.10 gives `‖∑ Y_k‖_ℰ ≤ C m₁ (n₁/r)² (β + 4V²ε₁ + 4N²ε₂) + C m₂ (n₂/r)² 4V²ε₁ + K_g |K| 4N²ε₂`
with `N = |Λ|` (`relNorm_sum_boxes`): the middle part `B_k` lives on at most `|U₂ k|²` pairs ("There are at most `Ch_0^{42}`
pairs of indices in the larger box"), so only the far part carries the volume of the cube.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `∑ᵢ |(eₓ - e_o)ᵢ|² ≤ 4`. -/
lemma sum_sq_single_sub_le (x o : σ) : ∑ i, ‖(Pi.single x 1 - Pi.single o 1 : σ → ℂ) i‖ ^ 2 ≤ 4 := by
  have hs : ∀ y : σ, ∑ i, ‖(Pi.single y 1 : σ → ℂ) i‖ ^ 2 = 1 := fun y => by
    simp [Pi.single_apply, apply_ite]
  have h : ∀ i, ‖(Pi.single x 1 - Pi.single o 1 : σ → ℂ) i‖ ^ 2 ≤
      2 * ‖(Pi.single x 1 : σ → ℂ) i‖ ^ 2 + 2 * ‖(Pi.single o 1 : σ → ℂ) i‖ ^ 2 := fun i => by
    have h1 := norm_sub_le ((Pi.single x 1 : σ → ℂ) i) ((Pi.single o 1 : σ → ℂ) i)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (‖(Pi.single x 1 : σ → ℂ) i‖ - ‖(Pi.single o 1 : σ → ℂ) i‖)]
  calc _ ≤ ∑ i, (2 * ‖(Pi.single x 1 : σ → ℂ) i‖ ^ 2 + 2 * ‖(Pi.single o 1 : σ → ℂ) i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hs]; norm_num

/-- `‖u vᵗ‖² ≤ ‖u‖² ‖v‖²`. -/
lemma norm_vecMulVec_sq_le (u v : σ → ℂ) :
    ‖Matrix.vecMulVec u v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans (le_of_eq ?_)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.vecMulVec_apply, norm_mul, mul_pow]

/-- `‖(eₓ - e_o)(e_y - e_o)ᵗ‖ ≤ 4`. -/
lemma norm_anchor_le (x y o : σ) :
    ‖Matrix.vecMulVec (Pi.single x 1 - Pi.single o 1 : σ → ℂ) (Pi.single y 1 - Pi.single o 1)‖ ≤ 4 := by
  have h := norm_vecMulVec_sq_le (Pi.single x 1 - Pi.single o 1 : σ → ℂ) (Pi.single y 1 - Pi.single o 1)
  have h2 := mul_le_mul (sum_sq_single_sub_le x o) (sum_sq_single_sub_le y o) (by positivity) (by norm_num)
  nlinarith [norm_nonneg (Matrix.vecMulVec (Pi.single x 1 - Pi.single o 1 : σ → ℂ) (Pi.single y 1 - Pi.single o 1))]

/-- **The norm of an anchored part**: at most `4 ∑_{(x,y) ∈ P} |Z_{xy}|`. -/
lemma norm_anchoredPart_le (Z : Matrix σ σ ℂ) (o : σ) (P : Finset (σ × σ)) :
    ‖anchoredPart Z o P‖ ≤ 4 * ∑ p ∈ P, ‖Z p.1 p.2‖ := by
  rw [anchoredPart, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_anchor_le p.1 p.2 o) (norm_nonneg _)

/-- The anchored part with entries at most `ε` on at most `B` pairs has norm at most `4 B ε`. -/
lemma norm_anchoredPart_le_of {Z : Matrix σ σ ℂ} {o : σ} {P : Finset (σ × σ)} {ε B : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ P, ‖Z p.1 p.2‖ ≤ ε) (hP : (P.card : ℝ) ≤ B) : ‖anchoredPart Z o P‖ ≤ 4 * (B * ε) := by
  refine (norm_anchoredPart_le Z o P).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc ∑ p ∈ P, ‖Z p.1 p.2‖ ≤ ∑ _p ∈ P, ε := Finset.sum_le_sum h
    _ = P.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B * ε := mul_le_mul_of_nonneg_right hP hε

/-- The anchored part with entries at most `ε` has norm at most `4 |σ|² ε`. -/
lemma norm_anchoredPart_le_card {Z : Matrix σ σ ℂ} {o : σ} {P : Finset (σ × σ)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ P, ‖Z p.1 p.2‖ ≤ ε) : ‖anchoredPart Z o P‖ ≤ 4 * ((Fintype.card σ : ℝ) ^ 2 * ε) := by
  refine norm_anchoredPart_le_of hε h ?_
  have : P.card ≤ Fintype.card (σ × σ) := Finset.card_le_univ P
  rw [Fintype.card_prod] at this
  rw [sq]
  exact_mod_cast this

/-- The pairs of sites of `Λ` with both sites in `U` number at most `|U|²`. -/
lemma card_filter_pairs_le {Λ : Finset (Fin 3 → ℤ)} (U : Finset (Fin 3 → ℤ)) (q : Λ × Λ → Prop) [DecidablePred q] :
    ((Finset.univ.filter fun p : Λ × Λ => (p.1.1 ∈ U ∧ p.2.1 ∈ U) ∧ q p).card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun p : Λ × Λ => (p.1.1 ∈ U ∧ p.2.1 ∈ U) ∧ q p)
    (t := U ×ˢ U) (fun p => (p.1.1, p.2.1)) (fun p hp => Finset.mem_product.2 (Finset.mem_filter.1 hp).2.1)
    (fun p _ p' _ h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Subtype.ext (Prod.ext_iff.1 h).2))
  rw [Finset.card_product] at h
  rw [sq]
  exact_mod_cast h

/-- `∑ᵢ (eₓ - e_o)ᵢ = 0`. -/
lemma sum_single_sub (x o : σ) : ∑ i, (Pi.single x 1 - Pi.single o 1 : σ → ℂ) i = 0 := by
  simp [Finset.sum_sub_distrib]

/-- **An anchored part has zero sums.** -/
lemma hasZeroSums_anchoredPart (Z : Matrix σ σ ℂ) (o : σ) (P : Finset (σ × σ)) : HasZeroSums (anchoredPart Z o P) := by
  constructor
  · funext i
    simp only [anchoredPart, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_one, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_single_sub, mul_zero, mul_zero]
  · funext j
    simp only [anchoredPart, Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, one_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have e : ∑ i, Z p.1 p.2 * ((Pi.single p.1 1 - Pi.single o 1 : σ → ℂ) i *
        (Pi.single p.2 1 - Pi.single o 1 : σ → ℂ) j) =
        Z p.1 p.2 * (Pi.single p.2 1 - Pi.single o 1 : σ → ℂ) j *
          ∑ i, (Pi.single p.1 1 - Pi.single o 1 : σ → ℂ) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, sum_single_sub, mul_zero]

omit [DecidableEq σ] in
/-- **The relative norm of a sum of box increments** (Proposition 6.10 with the anchored parts bounded entrywise, the middle
part by the size `V` of the larger boxes). -/
theorem relNorm_sum_boxes (hlocz : QD.M2Localization.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r (1 / 2) →
    ∀ Kg : ℝ, 0 ≤ Kg → (∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z → relNorm ℰ Z ≤ ENNReal.ofReal (Kg * ‖Z‖)) →
    ∀ (K : Type) [Fintype K] (Y : K → Matrix Λ Λ ℂ), (∀ k, HasZeroSums (Y k)) →
    ∀ (U₁ U₂ : K → Finset (Fin 3 → ℤ)) (o : K → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
    (∀ k, U₁ k ⊆ U₂ k ∧ (o k).1 ∈ U₁ k) →
    (∀ k, IsBoxWithSidesAtMost n₁ (U₁ k) ∧ IsBoxWithSidesAtMost n₂ (U₂ k)) →
    HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → r ≤ n₁ → n₁ ≤ n₂ →
    ∀ V : ℝ, 0 ≤ V → (∀ k, ((U₂ k).card : ℝ) ≤ V) →
    ∀ β ε₁ ε₂ : ℝ, 0 ≤ β → 0 ≤ ε₁ → 0 ≤ ε₂ → (∀ k, ‖Y k‖ ≤ β) →
    (∀ k (x y : Λ), (x.1 ∈ U₂ k ∧ y.1 ∈ U₂ k) → ¬(x.1 ∈ U₁ k ∧ y.1 ∈ U₁ k) → ‖Y k x y‖ ≤ ε₁) →
    (∀ k (x y : Λ), ¬(x.1 ∈ U₂ k ∧ y.1 ∈ U₂ k) → ‖Y k x y‖ ≤ ε₂) →
    relNorm ℰ (∑ k, Y k) ≤ ENNReal.ofReal (C * m₁ * (n₁ / r) ^ 2 *
        (β + 4 * (V ^ 2 * ε₁) + 4 * ((Fintype.card Λ : ℝ) ^ 2 * ε₂)) +
      C * m₂ * (n₂ / r) ^ 2 * (4 * (V ^ 2 * ε₁)) +
      Kg * (Fintype.card K * (4 * ((Fintype.card Λ : ℝ) ^ 2 * ε₂)))) := by
  obtain ⟨C, hC, hL⟩ := hlocz cstar (1 / 2) hc0 hc1 (by norm_num)
  refine ⟨C, hC, fun n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg hT K _ Y hY0 U₁ U₂ o n₁ n₂ m₁ m₂ hU hside hm₁ hm₂ hr₁ h₁₂
    V hV0 hV β ε₁ ε₂ hβ hε₁ hε₂ hY hY₁ hY₂ => ?_⟩
  obtain ⟨hmain, -⟩ := hL n Λ hΛ c hc hdeg ℰ r hr hfl K Y hY0 U₁ U₂ o n₁ n₂ m₁ m₂ hU hside hm₁ hm₂ hr₁ h₁₂
  set N : ℝ := (Fintype.card Λ : ℝ) with hN
  set PB : K → Finset (Λ × Λ) := fun k => Finset.univ.filter fun p : Λ × Λ =>
    (p.1.1 ∈ U₂ k ∧ p.2.1 ∈ U₂ k) ∧ ¬(p.1.1 ∈ U₁ k ∧ p.2.1 ∈ U₁ k) with hPB
  set PT : K → Finset (Λ × Λ) := fun k => Finset.univ.filter fun p : Λ × Λ =>
    ¬(p.1.1 ∈ U₂ k ∧ p.2.1 ∈ U₂ k) with hPT
  have hB : ∀ k, ‖anchoredPart (Y k) (o k) (PB k)‖ ≤ 4 * (V ^ 2 * ε₁) := fun k =>
    norm_anchoredPart_le_of hε₁ (fun p hp => hY₁ k p.1 p.2 (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp).2.2)
      ((card_filter_pairs_le (U₂ k) (fun p : Λ × Λ => ¬(p.1.1 ∈ U₁ k ∧ p.2.1 ∈ U₁ k))).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hV k) 2))
  have hT2 : ∀ k, ‖anchoredPart (Y k) (o k) (PT k)‖ ≤ 4 * (N ^ 2 * ε₂) := fun k =>
    norm_anchoredPart_le_card hε₂ fun p hp => hY₂ k p.1 p.2 (Finset.mem_filter.1 hp).2
  have hs1 : (⨆ k, (matOpNorm (Y k) + matOpNorm (anchoredPart (Y k) (o k) (PB k) +
      anchoredPart (Y k) (o k) (PT k)))) ≤ β + 4 * (V ^ 2 * ε₁) + 4 * (N ^ 2 * ε₂) := by
    refine Real.iSup_le (fun k => ?_) (by positivity)
    have h := norm_add_le (anchoredPart (Y k) (o k) (PB k)) (anchoredPart (Y k) (o k) (PT k))
    have e : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
    rw [e, e]
    linarith [hY k, hB k, hT2 k]
  have hs2 : (⨆ k, matOpNorm (anchoredPart (Y k) (o k) (PB k))) ≤ 4 * (V ^ 2 * ε₁) :=
    Real.iSup_le (fun k => hB k) (by positivity)
  have hsT : ‖∑ k, anchoredPart (Y k) (o k) (PT k)‖ ≤ Fintype.card K * (4 * (N ^ 2 * ε₂)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖anchoredPart (Y k) (o k) (PT k)‖ ≤ ∑ _k : K, 4 * (N ^ 2 * ε₂) := Finset.sum_le_sum fun k _ => hT2 k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hrT := (hT _ (QD.Lib.ZeroSums.hasZeroSums_sum Finset.univ _ fun k _ => hasZeroSums_anchoredPart (Y k) (o k) (PT k))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsT hKg))
  have hm₁0 : (0 : ℝ) ≤ C * m₁ * (n₁ / r) ^ 2 := by positivity
  have hm₂0 : (0 : ℝ) ≤ C * m₂ * (n₂ / r) ^ 2 := by positivity
  refine hmain.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs1 hm₁0))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs2 hm₂0))) hrT

end QD.FContinuation
