module

public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Lib.FamilyVariance
public import QD.Lib.Displacement
public import QD.Lib.MomentForcing
public import QD.Defs.M3.Band

/-!
# Library: the smooth multiplier bound for the cut-off displaced coefficients

proof of Lemma 7.13 and the proof of Lemma 13.8: the factor `((xᵢ - yᵢ)/h)^{200}` times a cube cutoff `χ(d/n')` is a Schur
multiplier of norm `≤ K(n'/h)^{200}`. `MultBound` is the conclusion of `M7aFourierCutoffClaim` for the multi-index `200eᵢ`;
`exists_multBound` takes the input `QD.M7aFourierCutoffClaim.Stmt` as a hypothesis. The displaced coefficient `h^{-202} Z^{[200eᵢ]}`
is the cut-off part `chiPart` plus the complementary part (`displace_eq_chiPart_add`); the cut-off part is bounded for one matrix
(`norm_chiPart_le`) and for a family through its row and column concatenations (`familyVariance_chiPart_le`). Also: `𝒱` of a sum
(`familyVariance_add_le`), and `𝒱` from quadratic forms (`familyVariance_le_of_forms`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.CutoffMultiplier

open QD.Lib.FamilyVariance

/-- The smooth multiplier bound with constant `K` for the cutoff `χ` and the multi-index `200eᵢ`: the conclusion of
`M7aFourierCutoffClaim` for matrices whose rows and columns carry the sites `π₁`, `π₂`. -/
def MultBound (χ : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (K : ℝ) : Prop :=
  ∀ r ℓ : ℝ, 0 < r → 0 < ℓ → ∀ (m₁ n₁ : Type) [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    (π₁ : m₁ → Fin 3 → ℤ) (π₂ : n₁ → Fin 3 → ℤ) (Z : Matrix m₁ n₁ ℂ),
    ‖Matrix.of fun p q => ((χ (fun j => ((π₁ p - π₂ q) j : ℝ) / r) *
        ∏ j, (((π₁ p - π₂ q) j : ℝ) / ℓ) ^ (Pi.single i 200 : Fin 3 → ℕ) j : ℝ) : ℂ) * Z p q‖ ≤
      K * (r / ℓ) ^ 200 * ‖Z‖

/-- The smooth multiplier bound holds with some constant (`M7aFourierCutoffClaim`). -/
lemma exists_multBound (hF : QD.M7aFourierCutoffClaim.Stmt) {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) (i : Fin 3) : ∃ K, 0 < K ∧ MultBound χ i K := by
  obtain ⟨K, hK, hb⟩ := hF χ hχ (Pi.single i 200)
  refine ⟨K, hK, fun r ℓ hr hℓ m₁ n₁ _ _ _ _ π₁ π₂ Z => ?_⟩
  have h := (hb r ℓ hr hℓ).2 m₁ n₁ π₁ π₂ Z
  rwa [QD.Lib.Moment.multiIndexAbs_single] at h

lemma MultBound.mono {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {K K' : ℝ} (h : MultBound χ i K) (hK : K ≤ K') :
    MultBound χ i K' := fun r ℓ hr hℓ m₁ n₁ _ _ _ _ π₁ π₂ Z =>
  (h r ℓ hr hℓ m₁ n₁ π₁ π₂ Z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (norm_nonneg _))

/-- The cut-off displaced multiplier `h^{-202} χ(d/n') dᵢ^{200}`, `d = π₁(p) - π₂(q)`, on a matrix whose rows and columns carry
sites. -/
noncomputable def cutMat {m₁ n₁ : Type*} (χ : (Fin 3 → ℝ) → ℝ) (n' h : ℝ) (i : Fin 3) (π₁ : m₁ → Fin 3 → ℤ)
    (π₂ : n₁ → Fin 3 → ℤ) (Z : Matrix m₁ n₁ ℂ) : Matrix m₁ n₁ ℂ :=
  Matrix.of fun p q => (((h ^ 202)⁻¹ * χ (fun j => ((π₁ p - π₂ q) j : ℝ) / n') * (((π₁ p - π₂ q) i : ℝ)) ^ 200 : ℝ) : ℂ) *
    Z p q

lemma prod_div_single (i : Fin 3) (d : Fin 3 → ℤ) (h : ℝ) :
    ∏ j, ((d j : ℝ) / h) ^ (Pi.single i 200 : Fin 3 → ℕ) j = (d i : ℝ) ^ 200 / h ^ 200 := by
  have e := QD.Lib.displacementMonomial_single i 200 d
  have e' : ((displacementMonomial (Pi.single i 200) d : ℤ) : ℝ) = ∏ j, (d j : ℝ) ^ (Pi.single i 200 : Fin 3 → ℕ) j := by
    simp [displacementMonomial]
  rw [Finset.prod_congr rfl fun j _ => div_pow (d j : ℝ) h _, Finset.prod_div_distrib, ← e', e, Finset.prod_pow_eq_pow_sum,
    ← multiIndexAbs, QD.Lib.Moment.multiIndexAbs_single]
  push_cast
  ring

/-- **The multiplier bound for the cut-off part**: `‖cutMat Z‖ ≤ K (n'/h)^{200} h^{-2} ‖Z‖`. -/
lemma norm_cutMat_le {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {K : ℝ} (hK : MultBound χ i K) {n' h : ℝ} (hn : 0 < n') (hh : 0 < h)
    {m₁ n₁ : Type} [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁] (π₁ : m₁ → Fin 3 → ℤ) (π₂ : n₁ → Fin 3 → ℤ)
    (Z : Matrix m₁ n₁ ℂ) : ‖cutMat χ n' h i π₁ π₂ Z‖ ≤ K * (n' / h) ^ 200 * (h ^ 2)⁻¹ * ‖Z‖ := by
  have e : cutMat χ n' h i π₁ π₂ Z = (((h ^ 2)⁻¹ : ℝ) : ℂ) • Matrix.of fun p q =>
      ((χ (fun j => ((π₁ p - π₂ q) j : ℝ) / n') *
        ∏ j, (((π₁ p - π₂ q) j : ℝ) / h) ^ (Pi.single i 200 : Fin 3 → ℕ) j : ℝ) : ℂ) * Z p q := by
    ext p q
    simp only [cutMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, prod_div_single]
    push_cast
    field_simp
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (h ^ 2)⁻¹ * ‖_‖ ≤ (h ^ 2)⁻¹ * (K * (n' / h) ^ 200 * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (hK n' h hn hh m₁ n₁ π₁ π₂ Z) (by positivity)
    _ = K * (n' / h) ^ 200 * (h ^ 2)⁻¹ * ‖Z‖ := by ring

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The cut-off part `h^{-202} χ((x - y)/n') (xᵢ - yᵢ)^{200} Z_{xy}` of the displaced coefficient. -/
noncomputable def chiPart (χ : (Fin 3 → ℝ) → ℝ) (n' h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  (((h ^ 202)⁻¹ : ℝ) : ℂ) • M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) Z)

/-- **The split of the displaced coefficient** into the cut-off part and the complementary part of the statement. -/
lemma displace_eq_chiPart_add (χ : (Fin 3 → ℝ) → ℝ) (n' h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) :
    (((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) Z = chiPart χ n' h i Z +
      (((h ^ 202)⁻¹ : ℝ) : ℂ) • (siteDisplace (Pi.single i 200) Z - M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) Z)) := by
  rw [chiPart, ← smul_add, add_sub_cancel]

lemma chiPart_entry (χ : (Fin 3 → ℝ) → ℝ) (n' h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) (x y : Λ) :
    chiPart χ n' h i Z x y =
      (((h ^ 202)⁻¹ * χ (fun j => ((x.1 - y.1) j : ℝ) / n') * (((x.1 - y.1) i : ℝ)) ^ 200 : ℝ) : ℂ) * Z x y := by
  simp only [chiPart, M3.siteCutoff, siteDisplace, Matrix.smul_apply, smul_eq_mul, QD.Lib.displacementMonomial_single,
    Pi.sub_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_intCast, Int.cast_pow]
  ring

lemma chiPart_eq_cutMat (χ : (Fin 3 → ℝ) → ℝ) (n' h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) :
    chiPart χ n' h i Z = cutMat χ n' h i Subtype.val Subtype.val Z := by
  ext x y
  rw [chiPart_entry]
  rfl

/-- The multiplier bound for the cut-off part of one coefficient. -/
lemma norm_chiPart_le {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {K : ℝ} (hK : MultBound χ i K) {n' h : ℝ} (hn : 0 < n') (hh : 0 < h)
    (Z : Matrix Λ Λ ℂ) : ‖chiPart χ n' h i Z‖ ≤ K * (n' / h) ^ 200 * (h ^ 2)⁻¹ * ‖Z‖ := by
  rw [chiPart_eq_cutMat]
  exact norm_cutMat_le hK hn hh _ _ Z

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The multiplier bound for a family**, through its row and column concatenations:
`𝒱(cut-off parts) ≤ (K (n'/h)^{200} h^{-2})² 𝒱`. -/
lemma familyVariance_chiPart_le {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {K : ℝ} (hK : MultBound χ i K) (hK0 : 0 ≤ K) {n' h : ℝ}
    (hn : 0 < n') (hh : 0 < h) (B : ι → Matrix Λ Λ ℂ) :
    familyVariance (fun ι => chiPart χ n' h i (B ι)) ≤ (K * (n' / h) ^ 200 * (h ^ 2)⁻¹) ^ 2 * familyVariance B := by
  have hrow : row (fun ι => chiPart χ n' h i (B ι)) = cutMat χ n' h i Subtype.val (fun q : ι × Λ => q.2.1) (row B) := by
    ext p q
    simp only [row, Matrix.of_apply, chiPart_entry, cutMat]
  have hcol : col (fun ι => chiPart χ n' h i (B ι)) = cutMat χ n' h i (fun p : ι × Λ => p.2.1) Subtype.val (col B) := by
    ext p q
    simp only [col, Matrix.of_apply, chiPart_entry, cutMat]
  have hK0' : 0 ≤ K * (n' / h) ^ 200 * (h ^ 2)⁻¹ := by positivity
  have hs : √(familyVariance fun ι => chiPart χ n' h i (B ι)) ≤ K * (n' / h) ^ 200 * (h ^ 2)⁻¹ * √(familyVariance B) := by
    rw [sqrt_familyVariance, sqrt_familyVariance, hrow, hcol, mul_max_of_nonneg _ _ hK0']
    exact max_le_max (norm_cutMat_le hK hn hh _ _ _) (norm_cutMat_le hK hn hh _ _ _)
  have h0 := familyVariance_nonneg (fun ι => chiPart χ n' h i (B ι))
  have h1 := familyVariance_nonneg B
  calc familyVariance (fun ι => chiPart χ n' h i (B ι)) = √(familyVariance fun ι => chiPart χ n' h i (B ι)) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ (K * (n' / h) ^ 200 * (h ^ 2)⁻¹ * √(familyVariance B)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = (K * (n' / h) ^ 200 * (h ^ 2)⁻¹) ^ 2 * familyVariance B := by rw [mul_pow, Real.sq_sqrt h1]

/-- `𝒱(A + B) ≤ 2𝒱(A) + 2𝒱(B)`: the triangle inequality for the concatenations. -/
lemma familyVariance_add_le (A B : ι → Matrix Λ Λ ℂ) :
    familyVariance (fun ι => A ι + B ι) ≤ 2 * familyVariance A + 2 * familyVariance B := by
  have hrow : row (fun ι => A ι + B ι) = row A + row B := by ext p q; simp [row]
  have hcol : col (fun ι => A ι + B ι) = col A + col B := by ext p q; simp [col]
  have hs : √(familyVariance fun ι => A ι + B ι) ≤ √(familyVariance A) + √(familyVariance B) := by
    rw [sqrt_familyVariance, sqrt_familyVariance, sqrt_familyVariance, hrow, hcol]
    refine max_le ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have h0 := familyVariance_nonneg (fun ι => A ι + B ι)
  have hA := familyVariance_nonneg A
  have hB := familyVariance_nonneg B
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  have hsq : familyVariance (fun ι => A ι + B ι) ≤ (√(familyVariance A) + √(familyVariance B)) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  nlinarith [sq_nonneg (√(familyVariance A) - √(familyVariance B))]

lemma euclidNormSq_conj (v : Λ → ℂ) : M3.euclidNormSq (fun x => conj (v x)) = M3.euclidNormSq v := by
  simp [M3.euclidNormSq]

/-- **`𝒱` from the quadratic forms** of (7.26): if `∑_ι (|B_ι f|² + |B_ιᵀ f|²) ≤ K |f|²` for all `f`, then `𝒱(B) ≤ K`. -/
lemma familyVariance_le_of_forms (B : ι → Matrix Λ Λ ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : Λ → ℂ, ∑ ι, (M3.euclidNormSq (B ι *ᵥ f) + M3.euclidNormSq ((B ι)ᵀ *ᵥ f)) ≤ K * M3.euclidNormSq f) :
    familyVariance B ≤ K := by
  have hcol : ‖col B‖ ≤ √K := by
    refine norm_le_of_sum_sq _ _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt hK]
    have e : ∑ p, ‖(col B *ᵥ v) p‖ ^ 2 = ∑ ι, M3.euclidNormSq (B ι *ᵥ v) := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [e]
    refine le_trans (Finset.sum_le_sum fun ι _ => le_add_of_nonneg_right ?_) (h v)
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : ‖row B‖ ≤ √K := by
    rw [← Matrix.l2_opNorm_conjTranspose]
    refine norm_le_of_sum_sq _ _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt hK]
    have e : ∑ p, ‖((row B)ᴴ *ᵥ v) p‖ ^ 2 = ∑ ι, M3.euclidNormSq ((B ι)ᵀ *ᵥ fun x => conj (v x)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun q _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, row, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [← Complex.norm_conj, map_sum]
      simp
    have hv := h fun x => conj (v x)
    rw [euclidNormSq_conj] at hv
    rw [e]
    refine le_trans (Finset.sum_le_sum fun ι _ => le_add_of_nonneg_left ?_) hv
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : √(familyVariance B) ≤ √K := by
    rw [sqrt_familyVariance]
    exact max_le hrow hcol
  exact (Real.sqrt_le_sqrt_iff hK).1 hs

end QD.Lib.CutoffMultiplier
