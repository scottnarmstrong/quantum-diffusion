module

public import QD.Proofs.M8Distances.PartFacts
public import QD.Proofs.M8Distances.PartNorm
public import QD.Lib.FejerPos
public import QD.Lib.TruncatedPartExposed

/-!
# Lemma 13.8: the parts of the inserted correction are Hermitian and small (proof of Lemma 13.6, proof of Lemma 13.8)

With `Ψ̂ = M8.fejerAverage h̃ Ψ` the Fejér average of a weight `Ψ = M8.weightMatrix …` with nonnegative lengths `h_j` (as in
`M8.IsStopRight`, `h_j = heightLength (1 - s') η_j`):
* `boxWeight_fejer_sub_one_posSemidef`: `Ψ_Q - Id ⪰ 0` (`Ψ ⪰ 0`, `Ψ̂ ⪰ 0`: `QD.Lib.FejerPos`; `boxWeight_sub_one_posSemidef`);
* `norm_boxEmbed_le`: `‖ι_Q X ι_Q^*‖ ≤ ‖X‖` (`‖ι_Q‖ ≤ 1`: `QD.Lib.TruncatedPartExposed.norm_boxIncl_le`);
* `corrPart_isHermitian_fejer`: each part is Hermitian for a Hermitian `Y'`;
* `norm_corrPart_le`: each part has norm at most `ℓ_in^{-10000}`;
* `truncatedCorrection_parts`: `Ỹ' = ∑ part i` with each part Hermitian and of norm `≤ ℓ_in^{-10000}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Ψ_Q - Id ⪰ 0` for the Fejér average of a weight with nonnegative lengths (§13.3, proof of Lemma
13.6). -/
lemma boxWeight_fejer_sub_one_posSemidef (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (γ : ℕ → ℝ) (q : ℕ) (hT : ℝ)
    (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ' : ℕ → ℝ) {h : ℕ → ℝ} (hh : ∀ j ∈ P, 0 ≤ h j)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (M8.boxWeight Q xQ γ q (M8.fejerAverage hT (M8.weightMatrix P K ℓin γ' h G)) - 1).PosSemidef :=
  boxWeight_sub_one_posSemidef
    (QD.Lib.FejerPos.posSemidef_fejerAverage hT (QD.Lib.FejerPos.posSemidef_weightMatrix P K ℓin γ' hh G))

/-- `‖ι_Q X ι_Q^*‖ ≤ ‖X‖`. -/
lemma norm_boxEmbed_le (Q : Finset (Fin 3 → ℤ)) (X : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ) :
    ‖M8.boxEmbed Q X‖ ≤ ‖X‖ := by
  have hI := QD.Lib.TruncatedPartExposed.norm_boxIncl_le (M := M) (Λ := Λ) Q
  rw [QD.Lib.TruncatedPartExposed.boxEmbed_eq]
  have h1 := Matrix.l2_opNorm_mul (QD.Lib.TruncatedPartExposed.boxIncl M Λ Q * X)
    (QD.Lib.TruncatedPartExposed.boxIncl M Λ Q)ᴴ
  have h2 := Matrix.l2_opNorm_mul (QD.Lib.TruncatedPartExposed.boxIncl M Λ Q) X
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  calc _ ≤ ‖QD.Lib.TruncatedPartExposed.boxIncl M Λ Q * X‖ * ‖QD.Lib.TruncatedPartExposed.boxIncl M Λ Q‖ := h1
    _ ≤ 1 * ‖X‖ * 1 := by
      gcongr
      exact h2.trans (mul_le_mul_of_nonneg_right hI (norm_nonneg _))
    _ = ‖X‖ := by ring

/-- **Each part is Hermitian** for a Hermitian drift integral `Y'` and the Fejér average of a weight. -/
lemma corrPart_isHermitian_fejer {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {hT : ℝ} {P : Finset ℕ} {K : Finset (Fin 3 → ℕ)}
    {ℓw : ℝ} {γ' : ℕ → ℝ} {h : ℕ → ℝ} (hh : ∀ j ∈ P, 0 ≤ h j) {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y'.IsHermitian) (hℓ : 0 ≤ ℓin) (i : Fin N) :
    (corrPart ℓin qmax γ (M8.fejerAverage hT (M8.weightMatrix P K ℓw γ' h G)) B assign xQ Y' i).IsHermitian :=
  corrPart_isHermitian hY hℓ i
    (posDef_of_sub_one (boxWeight_fejer_sub_one_posSemidef _ _ _ _ _ _ _ _ _ hh G))

/-- **Each part has norm at most `ℓ_in^{-10000}`** (proof of Lemma 13.6). -/
lemma norm_corrPart_le {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {hT : ℝ} {P : Finset ℕ} {K : Finset (Fin 3 → ℕ)}
    {ℓw : ℝ} {γ' : ℕ → ℝ} {h : ℕ → ℝ} (hh : ∀ j ∈ P, 0 ≤ h j) {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    (Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hℓ : 0 ≤ ℓin) (i : Fin N) :
    ‖corrPart ℓin qmax γ (M8.fejerAverage hT (M8.weightMatrix P K ℓw γ' h G)) B assign xQ Y' i‖ ≤
      ℓin ^ (-10000 : ℝ) :=
  (norm_boxEmbed_le _ _).trans
    (norm_truncatedBoxPart_le (boxWeight_fejer_sub_one_posSemidef _ _ _ _ _ _ _ _ _ hh G) (Real.rpow_nonneg hℓ _))

/-- **The inserted correction as a sum of small Hermitian parts** (proof of Lemma 13.6, proof of Lemma 13.8): the form in
which
`relNorm_circ_segment_le` takes the correction (`Y = ∑ i, part i`, each part Hermitian), with `‖part i‖ ≤ ℓ_in^{-10000}`. -/
lemma truncatedCorrection_parts {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {hT : ℝ} {P : Finset ℕ} {K : Finset (Fin 3 → ℕ)}
    {ℓw : ℝ} {γ' : ℕ → ℝ} {h : ℕ → ℝ} (hh : ∀ j ∈ P, 0 ≤ h j) {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y'.IsHermitian) (hℓ : 0 ≤ ℓin) :
    let part := corrPart ℓin qmax γ (M8.fejerAverage hT (M8.weightMatrix P K ℓw γ' h G)) B assign xQ Y'
    M8.truncatedCorrection ℓin qmax γ (M8.fejerAverage hT (M8.weightMatrix P K ℓw γ' h G)) B assign xQ Y' = ∑ i, part i ∧
      (∀ i, (part i).IsHermitian) ∧ ∀ i, ‖part i‖ ≤ ℓin ^ (-10000 : ℝ) :=
  ⟨truncatedCorrection_eq_sum _ _ _ _ _ _ _ _, fun i => corrPart_isHermitian_fejer hh hY hℓ i,
    fun i => norm_corrPart_le hh Y' hℓ i⟩

end QD.M8Distances
