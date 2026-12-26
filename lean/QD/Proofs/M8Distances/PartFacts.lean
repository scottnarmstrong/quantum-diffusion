module

public import QD.Proofs.M8Distances.SegGroups
public import QD.Lib.TruncatedPart

/-!
# Lemma 13.8: the parts of the inserted correction (proof of Lemma 13.6)

The inserted correction `Ỹ' = M8.truncatedCorrection …` is by definition the sum over the insertion boxes of the parts
`corrPart i = ι_Q Ψ_Q^{-1/2} T(Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}) Ψ_Q^{-1/2} ι_Q^*` (`Q = layerEnlarge Λ (B i)`,
`truncatedCorrection_eq_sum`). For a Hermitian drift integral `Y'` and positive definite box weights `Ψ_Q`:
* `isHermitian_rootPart`: the root parts of a Hermitian matrix are Hermitian;
* `corrPart_isHermitian`: each part is Hermitian (`QD.Lib.TruncatedPart.truncatedPart_facts`);
* `corrPart_support`: the blocks of each part vanish off the enlarged box `Q`;
* `corrPart_root_support`: with the groups of `insertion_groups`, the blocks of `corrPart i` vanish unless both sites lie within
  `C₁h̃` of the root `.inl (o i)` (the support clause of `segment_farSum_le` with `b' = C₁h̃`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The part of the inserted correction on the `i`-th insertion box (proof of Lemma 13.6). -/
noncomputable def corrPart (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ)
    (Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i : Fin N) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  M8.boxEmbed (M8.layerEnlarge Λ (B i))
    (M8.truncatedBoxPart (ℓin ^ (-10000 : ℝ)) (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψhat)
      (M8.boxRestrict (M8.layerEnlarge Λ (B i)) (∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y' r)))

/-- The inserted correction is the sum of its parts. -/
lemma truncatedCorrection_eq_sum (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ)
    (Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.truncatedCorrection ℓin qmax γ Ψhat B assign xQ Y' = ∑ i, corrPart ℓin qmax γ Ψhat B assign xQ Y' i :=
  rfl

/-- The root parts of a Hermitian matrix are Hermitian: `(PₓYPₓ)^* = PₓYPₓ` and `(PₓYP_y + P_yYPₓ)^* = P_yYPₓ + PₓYP_y`. -/
lemma isHermitian_rootPart {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y.IsHermitian) (r : Root Λ) :
    (M8.rootPart Y r).IsHermitian := by
  have key : ∀ x y : Λ, (siteProj M x * Y * siteProj M y)ᴴ = siteProj M y * Y * siteProj M x := by
    intro x y
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, QD.Lib.M8Shared.conjTranspose_siteProj,
      QD.Lib.M8Shared.conjTranspose_siteProj, hY.eq, Matrix.mul_assoc]
  cases r with
  | inl x => exact key x x
  | inr b =>
    change (siteProj M b.1.1 * Y * siteProj M b.upper + siteProj M b.upper * Y * siteProj M b.1.1)ᴴ =
      siteProj M b.1.1 * Y * siteProj M b.upper + siteProj M b.upper * Y * siteProj M b.1.1
    rw [Matrix.conjTranspose_add, key, key, add_comm]

/-- **Each part of the inserted correction is Hermitian** (for a Hermitian `Y'` and positive definite box weights). -/
lemma corrPart_isHermitian {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y'.IsHermitian) (hℓ : 0 ≤ ℓin) (i : Fin N)
    (hW : (M8.boxWeight (M := M) (Λ := Λ) (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψhat).PosDef) :
    (corrPart ℓin qmax γ Ψhat B assign xQ Y' i).IsHermitian := by
  have hsum : (∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y' r).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun r _ => (isHermitian_rootPart hY r).eq
  have hres : (M8.boxRestrict (M8.layerEnlarge Λ (B i))
      (∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y' r)).IsHermitian := hsum.submatrix _
  exact (QD.Lib.TruncatedPart.truncatedPart_facts _ hW hres (Real.rpow_nonneg hℓ _)).1

/-- The blocks of a part vanish off its enlarged box. -/
lemma corrPart_support {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {i : Fin N} {x y : Λ}
    (h : block (corrPart ℓin qmax γ Ψhat B assign xQ Y' i) x y ≠ 0) :
    x.1 ∈ M8.layerEnlarge Λ (B i) ∧ y.1 ∈ M8.layerEnlarge Λ (B i) :=
  block_boxEmbed_ne_zero h

/-- With sites `o i` such that the enlarged boxes lie within `b'` of them (`insertion_groups`, `b' = C₁h̃`), the blocks of
`corrPart i` vanish unless both sites lie within `b'` of the root `.inl (o i)`. -/
lemma corrPart_root_support {ℓin : ℝ} {qmax : ℕ} {γ : ℕ → ℝ} {Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {o : Fin N → Λ} {b' : ℝ}
    (ho : ∀ i, ∀ w ∈ M8.layerEnlarge Λ (B i), (supDist w (o i).1 : ℝ) ≤ b') (i : Fin N) (x y : Λ)
    (h : block (corrPart ℓin qmax γ Ψhat B assign xQ Y' i) x y ≠ 0) :
    (supDist x.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b' ∧
      (supDist y.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b' :=
  ⟨ho i x.1 (corrPart_support h).1, ho i y.1 (corrPart_support h).2⟩

end QD.M8Distances
