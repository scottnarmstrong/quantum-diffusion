module

public import QD.Proofs.M8Corner.Norms
public import QD.Proofs.M8Corner.Haar
public import QD.Proofs.M8Corner.Event
public import QD.Proofs.M8Corner.Density
public import QD.Proofs.M8Corner.Large

/-!
# Lemma 13.14, step 3: rotations of a good sample

The site rotations, the balance of the rotated row, the numerical bound for the auxiliary rows, and the membership of a good
rotated sample in the event of Lemma 13.13.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexConjugate ComplexOrder

namespace QD.M8Corner

variable {Λ : Finset (Fin 3 → ℤ)} {M p : ℕ}

/-- The block at `x` of the rotation: the identity at a pivot site, the transpose of the unitary `V x` elsewhere. -/
def siteRot (piv : Finset Λ) (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) (x : Λ) : Matrix (Fin M) (Fin M) ℂ :=
  if x ∈ piv then 1 else (V x : Matrix (Fin M) (Fin M) ℂ)ᵀ

lemma siteRot_mul_conjTranspose (piv : Finset Λ) (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) (x : Λ) :
    siteRot piv V x * (siteRot piv V x)ᴴ = 1 := by
  unfold siteRot
  split_ifs
  · rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have h : (V x : Matrix (Fin M) (Fin M) ℂ)ᴴ * (V x : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (V x).2
  have h1 := congrArg Matrix.transpose h
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at h1

lemma siteRot_map_star (piv : Finset Λ) (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) {x : Λ} (hx : x ∉ piv) :
    (siteRot piv V x).map star = (V x : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  rw [siteRot, ite_eq_right hx]
  rfl

/-- The site norms are unchanged by the rotation. -/
lemma siteRowNorm_rot (piv : Finset Λ) (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) (w : Λ × Fin M → ℂ) (x : Λ) :
    M8.siteRowNorm (w ᵥ* (blockU (siteRot piv V))ᴴ) x = M8.siteRowNorm w x := by
  unfold M8.siteRowNorm
  congr 1
  have h : ((siteRot piv V x).map star)ᴴ * (siteRot piv V x).map star = 1 := by
    have e : ((siteRot piv V x).map star)ᴴ = (siteRot piv V x)ᵀ := by
      ext a b
      simp [Matrix.conjTranspose_apply]
    have h1 := congrArg Matrix.transpose (siteRot_mul_conjTranspose piv V x)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
    rw [e]
    exact mul_eq_one_comm.1 h1
  simp_rw [vecMul_blockU_conjTranspose]
  exact sum_normSq_mulVec _ h _

/-- The balance condition after the rotation, as a condition on `V`. -/
def Unbalanced (Θ : ℝ) (Λ' : Finset (Fin 3 → ℤ)) (piv : Finset Λ) (w : Λ × Fin M → ℂ)
    (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) : Prop :=
  ∃ x : Λ, (x.1 ∈ Λ' ∧ x ∉ piv) ∧ ∃ o : Fin M,
    ‖((V x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) o‖ < (Θ ^ 20)⁻¹ * M8.siteRowNorm w x

lemma measure_unbalanced_le {Θ : ℝ} (hΘ : 0 < Θ) {Λ' : Finset (Fin 3 → ℤ)} (hΛ : Λ' ⊆ Λ) (piv : Finset Λ)
    (w : Λ × Fin M → ℂ) (h1 : (Λ'.card : ℝ) * M ≤ Θ ^ (3.2 : ℝ)) (hM : (M : ℝ) ≤ Θ ^ (0.001 : ℝ))
    (hbal : Θ ^ (3.2 : ℝ) * ((Θ ^ 20)⁻¹ * Θ ^ 8 + 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2) ≤ 1 / 4) :
    (Measure.pi fun _ : Λ => haarU M) {V | Unbalanced Θ Λ' piv w V} ≤ ENNReal.ofReal (1 / 4) := by
  set c : ℝ := (Θ ^ 20)⁻¹ * Θ ^ 8 + 2 * (M : ℝ) / (Θ ^ 8) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set s := Finset.univ.filter fun x : Λ => x.1 ∈ Λ' with hs
  have hone : ∀ (x : Λ) (o : Fin M), (Measure.pi fun _ : Λ => haarU M)
      {V | ‖((V x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) o‖ < (Θ ^ 20)⁻¹ * M8.siteRowNorm w x} ≤
        ENNReal.ofReal c := by
    intro x o
    have h := haarU_component_le (fun b => w (x, b)) o (r := (Θ ^ 20)⁻¹) (K := Θ ^ 8) (by positivity)
      (by positivity)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← hc] at h
    refine le_trans ?_ h
    have hm := measurePreserving_eval (fun _ : Λ => haarU M) x
    exact le_trans (le_of_eq rfl) (hm.measure_preimage (MeasurableSet.nullMeasurableSet (s :=
      {U : Matrix.unitaryGroup (Fin M) ℂ | ‖((U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) o‖ <
        (Θ ^ 20)⁻¹ * M8.siteRowNorm w x}) (by
      refine (isOpen_lt ?_ continuous_const).measurableSet
      exact ((continuous_apply o).comp
        (continuous_subtype_val.matrix_conjTranspose.matrix_mulVec continuous_const)).norm))).le
  have hsub : {V | Unbalanced Θ Λ' piv w V} ⊆ ⋃ x ∈ s, ⋃ o ∈ (Finset.univ : Finset (Fin M)),
      {V | ‖((V x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) o‖ <
        (Θ ^ 20)⁻¹ * M8.siteRowNorm w x} := by
    rintro V ⟨x, ⟨hx, -⟩, o, ho⟩
    exact Set.mem_biUnion (x := x) (by simpa [hs] using hx) (Set.mem_biUnion (x := o) (Finset.mem_univ _) ho)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ x ∈ s, (Measure.pi fun _ : Λ => haarU M) (⋃ o ∈ (Finset.univ : Finset (Fin M)),
      {V | ‖((V x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) o‖ <
        (Θ ^ 20)⁻¹ * M8.siteRowNorm w x}) ≤ M * ENNReal.ofReal c := by
    intro x _
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun o _ => hone x o).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, show s.card = Λ'.card from QD.Lib.card_filter_mem hΛ, ← mul_assoc,
    ← Nat.cast_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hbal)
  push_cast
  refine mul_le_mul h1 (add_le_add le_rfl ?_) hc0 (Real.rpow_nonneg hΘ.le _)
  gcongr

/-- The four failure probabilities of the auxiliary rows add up to at most `1/4`. -/
lemma rows_numeric {ctr Ctr Cη CD D Θ η : ℝ} (hL : LargeFacts ctr Ctr Cη CD D Θ)
    (hηe : η⁻¹ ≤ Real.exp (Cη * Θ)) (hp : (p : ℝ) ≤ Θ ^ (0.003 : ℝ)) {X₁ X₂ : ℝ} (hX₁0 : 0 ≤ X₁) (hX₂0 : 0 ≤ X₂)
    (hX₁ : X₁ ≤ Θ ^ (3.2 : ℝ) * η⁻¹)
    (hX₂ : X₂ ≤ Θ ^ (3.2 : ℝ) * ((1 + p) ^ 2 * Real.exp (-(Θ ^ (0.98 : ℝ))))) :
    ENNReal.ofReal (p * ((Θ ^ 6)⁻¹ + 2 / (Θ ^ 9 * (Θ ^ 6)⁻¹) ^ 2)) +
        ENNReal.ofReal (2 * (1 + p * (Θ ^ 9) ^ 2) * X₁ / (Real.exp ((11 + 2 * Cη) * Θ)) ^ 2) +
        ENNReal.ofReal (2 * (1 + p * (Θ ^ 9) ^ 2) * X₂ / (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) ^ 2) +
        ENNReal.ofReal (2 * (Θ ^ 10)⁻¹ / √(ctr / (5 * Θ))) ≤ ENNReal.ofReal (1 / 4) := by
  have hΘ1 := hL.one_le
  have hΘ : 0 < Θ := by linarith
  have hpΘ : (p : ℝ) ≤ Θ := by
    refine hp.trans ?_
    conv_rhs => rw [← Real.rpow_one Θ]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
  have hK : 1 + (p : ℝ) * (Θ ^ 9) ^ 2 ≤ 1 + Θ ^ 19 := by
    have e : Θ ^ 19 = Θ * (Θ ^ 9) ^ 2 := by ring
    rw [e]
    gcongr
  have h1 : p * ((Θ ^ 6)⁻¹ + 2 / (Θ ^ 9 * (Θ ^ 6)⁻¹) ^ 2) ≤ 1 / 16 := by
    have e : Θ ^ 9 * (Θ ^ 6)⁻¹ = Θ ^ 3 := by
      have := hΘ.ne'
      field_simp
    have e2 : (Θ ^ 6)⁻¹ + 2 / (Θ ^ 3) ^ 2 = 3 * (Θ ^ 6)⁻¹ := by
      rw [← pow_mul]
      ring
    rw [e, e2]
    refine le_trans ?_ hL.coef
    rw [← mul_assoc, mul_comm (p : ℝ) 3]
    gcongr
  have h2 : 2 * (1 + p * (Θ ^ 9) ^ 2) * X₁ / (Real.exp ((11 + 2 * Cη) * Θ)) ^ 2 ≤ 1 / 16 := by
    have e : (Real.exp ((11 + 2 * Cη) * Θ)) ^ 2 = (Real.exp (-(2 * (11 + 2 * Cη) * Θ)))⁻¹ := by
      rw [Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
      ring_nf
    rw [e, div_inv_eq_mul]
    refine le_trans ?_ hL.sum1
    gcongr
    exact hX₁.trans (mul_le_mul_of_nonneg_left hηe (Real.rpow_nonneg hΘ.le _))
  have h3 : 2 * (1 + p * (Θ ^ 9) ^ 2) * X₂ / (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) ^ 2 ≤ 1 / 16 := by
    have hp2 : (1 + (p : ℝ)) ^ 2 ≤ 4 * Θ := by
      have h4 : (p : ℝ) ≤ √Θ := by
        refine hp.trans ?_
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
      have h5 : 1 ≤ √Θ := Real.one_le_sqrt.2 hΘ1
      have h6 := pow_le_pow_left₀ (by positivity) (show 1 + (p : ℝ) ≤ 2 * √Θ by linarith) 2
      rw [mul_pow, Real.sq_sqrt hΘ.le] at h6
      linarith
    have e : Real.exp (-(Θ ^ (0.98 : ℝ))) / (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) ^ 2 =
        Real.exp (-(0.2 * Θ ^ (0.98 : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    refine le_trans ?_ hL.sum2
    rw [← e, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_assoc (2 * (1 + Θ ^ 19))]
    refine mul_le_mul (by linarith) (hX₂.trans ?_) hX₂0 (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 (Real.exp_pos _).le) (Real.rpow_nonneg hΘ.le _)
  have h4 := hL.anti
  refine (add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2))
    (ENNReal.ofReal_le_ofReal h3)) (ENNReal.ofReal_le_ofReal h4)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma card_coords {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ) :
    (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Q).card = Q.card * M := by
  have e : (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Q) =
      (Finset.univ.filter fun x : Λ => x.1 ∈ Q) ×ˢ Finset.univ := by
    ext i
    simp
  rw [e, Finset.card_product, QD.Lib.card_filter_mem hQ, Finset.card_univ, Fintype.card_fin]

/-- The pivot columns are unchanged by the rotation. -/
lemma conjTranspose_blockU_pivot (V : Λ → Matrix.unitaryGroup (Fin M) ℂ) (E : Fin p → Λ × Fin M)
    (q : Λ × Fin M) (j : Fin p) :
    (blockU (siteRot (M8.pivotSites E) V))ᴴ q (E j) = if q = E j then 1 else 0 := by
  have hp : (E j).1 ∈ M8.pivotSites E := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Matrix.conjTranspose_apply, blockU, Matrix.of_apply, siteRot, ite_eq_left hp]
  by_cases h : q = E j
  · subst h
    simp
  rw [ite_eq_right h]
  split_ifs with h1
  · rw [Matrix.one_apply_ne fun h2 => h (Prod.ext h1.symm h2.symm), star_zero]
  · exact star_zero _

/-- Good rows and balanced rotations give a point of the event of Lemma 13.13. -/
lemma mem_transportSet_of_good {ctr Ctr Cη CD D Θ E η : ℝ} (hL : LargeFacts ctr Ctr Cη CD D Θ)
    {Λ' Λ'₀ : Finset (Fin 3 → ℤ)} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hη : 0 < η)
    {r : ℝ} (hr : r = (Θ ^ 10)⁻¹) (𝓔₀ : Fin p → Λ × Fin M) (hE : Function.Injective 𝓔₀)
    (hE0 : ∀ i, (𝓔₀ i).1.1 ∈ Λ'₀) (Ds : Finset Λ) (o : Λ → Fin M)
    (hD1 : 2 * M8.cMany ctr Ctr * Λ'.card ≤ Ds.card) (hD2 : ∀ x ∈ Ds, x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀)
    (g : (Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) (V : Λ → Matrix.unitaryGroup (Fin M) ℂ)
    (hgood : GoodRows η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) 𝓔₀
      (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ')
      (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ'₀) Ds (fun x => (x, o x))
      (Real.exp ((11 + 2 * Cη) * Θ)) (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) r (auxRows g))
    (hbal : ¬ Unbalanced Θ Λ' (M8.pivotSites 𝓔₀)
      (M8.interpRow η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) (auxRows g) 𝓔₀) V) :
    (blockU (siteRot (M8.pivotSites 𝓔₀) V) * H * (blockU (siteRot (M8.pivotSites 𝓔₀) V))ᴴ,
      auxRows g * (blockU (siteRot (M8.pivotSites 𝓔₀) V))ᴴ) ∈
        transportSet η E Θ ctr Ctr CD (11 + 2 * Cη) Λ' Λ'₀ := by
  have hΘ1 := hL.one_le
  have hΘ : 0 < Θ := by linarith
  have hzi : 0 < ((E : ℂ) + Complex.I * (η : ℂ)).im := by simpa using hη
  set B := blockU (siteRot (M8.pivotSites 𝓔₀) V) with hB
  have hB1 : B * Bᴴ = 1 := blockU_mul_conjTranspose _ (siteRot_mul_conjTranspose _ V)
  have hB2 : Bᴴ * B = 1 := mul_eq_one_comm.1 hB1
  set G := matResolvent H ((E : ℂ) + Complex.I * (η : ℂ)) with hG
  have hres : matResolvent (B * H * Bᴴ) ((E : ℂ) + Complex.I * (η : ℂ)) = B * G * Bᴴ :=
    matResolvent_conj B H hB1 hH hzi
  obtain ⟨hsub, hw⟩ := interpRow_conj η G B hB2 (auxRows g) 𝓔₀ (conjTranspose_blockU_pivot V 𝓔₀)
  obtain ⟨hu, hS1, hS2, hcnt⟩ := hgood
  set w := M8.interpRow η G (auxRows g) 𝓔₀ with hwd
  have hn : ∀ x, M8.siteRowNorm (w ᵥ* Bᴴ) x = M8.siteRowNorm w x := siteRowNorm_rot _ V w
  have hle : ∀ (Q : Finset (Fin 3 → ℤ)) (τ : ℝ), 0 ≤ τ →
      ∑ i ∈ Finset.univ.filter (fun i : Λ × Fin M => i.1.1 ∈ Q), ‖w i‖ ^ 2 ≤ τ ^ 2 →
      ∀ x : Λ, x.1 ∈ Q → M8.siteRowNorm w x ≤ τ := by
    intro Q τ hτ h x hx
    unfold M8.siteRowNorm
    rw [Real.sqrt_le_left hτ]
    refine le_trans ?_ h
    have hinj : Function.Injective fun a : Fin M => (x, a) := fun a b h => (Prod.ext_iff.1 h).2
    rw [← Finset.sum_image (f := fun i => ‖w i‖ ^ 2) hinj.injOn]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    simpa using hx
  have hcc : (M8.cCut (11 + 2 * Cη) Θ)⁻¹ = Real.exp ((11 + 2 * Cη) * Θ) := by
    rw [M8.cCut, ← Real.exp_neg, neg_neg]
  refine ⟨𝓔₀, hE, hE0, ?_, ?_⟩
  · change IsUnit (((auxRows g * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) •
      matResolvent (B * H * Bᴴ) ((E : ℂ) + Complex.I * (η : ℂ)))).submatrix Fin.castSucc id).submatrix id 𝓔₀)
    rw [hres, hsub]
    exact hu
  change let w' := M8.interpRow η (matResolvent (B * H * Bᴴ) ((E : ℂ) + Complex.I * (η : ℂ))) (auxRows g * Bᴴ) 𝓔₀
    (∀ x : Λ, x.1 ∈ Λ' → M8.siteRowNorm w' x ≤ (M8.cCut (11 + 2 * Cη) Θ)⁻¹) ∧ M8.IsBalanced Θ Λ' w' 𝓔₀ ∧
    M8.cMany ctr Ctr * (Λ'.card : ℝ) ≤
      ((Finset.univ.filter fun x : Λ => x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        -(10 * Real.log Θ) ≤ M8.logRowSize (M8.cCut (11 + 2 * Cη) Θ) w' x).card : ℝ) ∧
    ¬ ∃ x : Λ, x.1 ∈ Λ'₀ ∧ -(10 * Real.log Θ) - CD * Θ ^ (0.95 : ℝ) ≤ M8.logRowSize (M8.cCut (11 + 2 * Cη) Θ) w' x
  rw [hres, hw]
  intro w'
  refine ⟨fun x hx => ?_, fun x hx hxp a => ?_, ?_, ?_⟩
  · rw [show w' = w ᵥ* Bᴴ from rfl, hn, hcc]
    exact hle Λ' _ (Real.exp_pos _).le hS1 x hx
  · have e : w' (x, a) = ((V x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w (x, b)) a := by
      change (w ᵥ* Bᴴ) (x, a) = _
      rw [hB, vecMul_blockU_conjTranspose, siteRot_map_star _ V hxp]
    rw [show M8.siteRowNorm w' x = M8.siteRowNorm w x from hn x, e, Real.rpow_neg hΘ.le,
      show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_contra hc
    exact hbal ⟨x, ⟨hx, hxp⟩, a, not_le.1 hc⟩
  · set bad := Ds.filter fun x => ‖w (x, o x)‖ < r with hbad
    have h1 : Ds \ bad ⊆ Finset.univ.filter fun x : Λ => x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        -(10 * Real.log Θ) ≤ M8.logRowSize (M8.cCut (11 + 2 * Cη) Θ) w' x := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hD2 x hx1).1, (hD2 x hx1).2, ?_⟩
      have h2 : r ≤ ‖w (x, o x)‖ := not_lt.1 fun h => hx2 (Finset.mem_filter.2 ⟨hx1, h⟩)
      have h3 : ‖w (x, o x)‖ ≤ M8.siteRowNorm w x := by
        unfold M8.siteRowNorm
        refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
        exact Finset.single_le_sum (f := fun a => ‖w (x, a)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (o x))
      have hr0 : 0 < r := by rw [hr]; positivity
      have h4 : Real.log r = -(10 * Real.log Θ) := by
        rw [hr, Real.log_inv, Real.log_pow]
        norm_num
      rw [M8.logRowSize, show M8.siteRowNorm w' x = M8.siteRowNorm w x from hn x, ← h4]
      exact Real.log_le_log hr0 ((h2.trans h3).trans (le_max_right _ _))
    have h5 : (Ds.card : ℝ) ≤ 2 * (Ds \ bad).card := by
      have h6 : (Ds \ bad).card + bad.card = Ds.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      exact_mod_cast (show Ds.card ≤ 2 * (Ds \ bad).card by omega)
    have h7 : ((Ds \ bad).card : ℝ) ≤ _ := Nat.cast_le.2 (Finset.card_le_card h1)
    linarith
  · rintro ⟨x, hx, h⟩
    have h1 : M8.siteRowNorm w x ≤ Real.exp (-(0.4 * Θ ^ (0.98 : ℝ))) := hle Λ'₀ _ (Real.exp_pos _).le hS2 x hx
    have h2 : M8.cCut (11 + 2 * Cη) Θ ≤ Real.exp (-(0.4 * Θ ^ (0.98 : ℝ))) :=
      Real.exp_le_exp.2 (neg_le_neg hL.cut)
    have h3 : M8.logRowSize (M8.cCut (11 + 2 * Cη) Θ) w' x ≤ -(0.4 * Θ ^ (0.98 : ℝ)) := by
      rw [M8.logRowSize, show M8.siteRowNorm w' x = M8.siteRowNorm w x from hn x]
      refine (Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le h2 h1)).trans_eq (Real.log_exp _)
    have h4 := hL.drop
    linarith

end QD.M8Corner
