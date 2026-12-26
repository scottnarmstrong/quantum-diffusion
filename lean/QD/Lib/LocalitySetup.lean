module

public import QD.Lib.LocalityCentred
public import QD.Defs.M3.Band
public import QD.Lib.BlockSchur
public import QD.Lib.CellAverage
public import QD.Lib.PairBounds
public import QD.Lib.Semicircle
public import QD.Lib.Walk

/-!
# Library: The undifferentiated factors (Lemma 7.10, Step 1)

The band approximations of the resolvents in operator norm (Schur test on blocks), of `𝓘`, `X`, `𝓡`, `𝓡'`
from them, the range of the grid average, and the bounds for `κ` and `α` of the transform from the semicircle equation.

Moved unchanged from `Proofs/M2Locality/Setup.lean` (Lemma 7.10; also used for `M3LocderivClaim`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.Locality

open QD.Lib.Approx QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A band resolvent: the block sums of the error give the operator norm by the block Schur test. -/
lemma ap_resolvent {W δ b' : ℝ} {k u : ℕ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hu : k + 2 ≤ u) (hG : ‖G‖ ≤ W ^ k) (h : M3.HasBlockSumBandApprox b' δ G) (hδ1 : δ ≤ 1) :
    Ap W δ opn (Rng Prod.fst b') u G ∧ Ap W δ opn (Rng Prod.fst b') u Gᴴ := by
  obtain ⟨Z, hZr, hrow, hcol⟩ := h
  have hrng : Rng Prod.fst b' Z := by
    intro x y hxy
    by_contra h0
    exact hxy (congrFun (congrFun (hZr x.1 y.1 (not_le.1 h0)) x.2) y.2)
  have herr : ‖G - Z‖ ≤ 2 * δ := by
    refine QD.Lib.BlockSchur.norm_le_of_block_le (G - Z)
      (fun x y => ‖block (G - Z) x y‖ + ‖block (G - Z) y x‖) (2 * δ) (mul_nonneg zero_le_two hδ)
      (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ _ => add_comm _ _) (fun x => ?_)
      (fun x y => le_add_of_nonneg_right (norm_nonneg _))
    rw [Finset.sum_add_distrib, two_mul]
    exact add_le_add (hrow x) (hcol x)
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have hu' : W ^ k ≤ W ^ u := pow_le_pow_right₀ hW1 (by omega)
  have h2 : 2 * δ ≤ W ^ u * δ :=
    mul_le_mul_of_nonneg_right (hW.trans (le_self_pow₀ hW1 (by omega))) hδ
  have hZ : ‖Z‖ ≤ W ^ u := by
    have h3 : ‖Z‖ ≤ ‖G‖ + ‖G - Z‖ := norm_le_norm_add_norm_sub _ _
    have h4 := two_pow_le hW (a := k + 1) (M := u) (by omega)
    have h5 : (2 : ℝ) ≤ W ^ (k + 1) := hW.trans (le_self_pow₀ hW1 (by omega))
    have h6 : W ^ k ≤ W ^ (k + 1) := pow_le_pow_right₀ hW1 (by omega)
    linarith
  have hA : Ap W δ opn (Rng Prod.fst b') u G := ⟨hG.trans hu', Z, hrng, hZ, herr.trans h2⟩
  refine ⟨hA, hA.map (L := fun Z => Zᴴ) (m := 0) hW (fun a b => Matrix.conjTranspose_sub a b) (fun a => ?_)
    (fun _ => Rng.conjTranspose) (by omega) hδ⟩
  rw [pow_zero, one_mul]
  exact (Matrix.l2_opNorm_conjTranspose a).le

/-- `1 - t Y` for `t ∈ [0, 1]`. -/
lemma ap_one_sub {W δ w : ℝ} {N N' : ℕ} {Y : Matrix Λ Λ ℂ} {t : ℝ} (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hY : Ap W δ opn (Rng id w) N Y) (hN : N < N') :
    Ap W δ opn (Rng id w) N' (1 - (t : ℂ) • Y) := by
  have h1 := ap_csmul (M := N) hY hW hδ opn_smul (c := (t : ℂ)) (k := 0) (norm_coe_le_pow hW ht0 ht1)
    (fun _ => Rng.smul _) (by omega)
  exact (ap_one (n := Λ) (pos := id) hW hδ hw).sub h1 hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega) hN

/-- `𝓘`, `𝓡`, `𝓡'` and `X` from the band approximations of the two resolvents and of the inverses, `inv`. -/
lemma pairOK_of {W δ U b' s s' : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : Scales M W δ U u) (hS : WalkOK S) (hb : 1 ≤ b') (hbU : b' ≤ U) (hs : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1)
    (hG1 : Ap W δ opn (Rng Prod.fst b') u G₁) (hG2 : Ap W δ opn (Rng Prod.fst b') u G₂) (P : Matrix Λ Λ ℂ → Prop)
    (inv : ∀ Z : Matrix Λ Λ ℂ, Ap W δ opn (Rng id (2 * b')) (3 * u) Z → P Z →
      Ap W δ opn (Rng id (2 * U)) (7 * u) Z⁻¹)
    (h1 : P (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (h2 : P (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hL : P (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (hR : P (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂))) :
    PairOK W δ U u S s s' G₁ G₂ ∧ Ap W δ opn (Rng id b') (2 * u + 1) (twoRes G₁ G₂) := by
  have hW := h.hW
  have hδ := h.hδ
  have hu := h.hu
  have hM1 := h.hM1
  have hSap : Ap W δ opn (Rng id 1) 0 (cplx S) := Ap.exact hW hδ hS.range (by rw [pow_zero]; exact hS.norm)
  have htwo : ∀ {Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Ap W δ opn (Rng Prod.fst b') u Z → ‖Z'‖ ≤ W ^ u →
      Ap W δ opn (Rng id b') (2 * u + 1) (twoRes Z Z') := fun hZ hZ' =>
    ap_twoRes_band hM1 hZ (ap_bdd hW hδ hZ') hW hδ (by omega)
  have hres : ∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Ap W δ opn (Rng Prod.fst b') u G →
      P (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) → ResOK W δ U u S s G := by
    intro G hG hP
    refine ⟨hG.imp fun _ h => h.mono hbU, ?_⟩
    have h3 := ap_band_mul (v := 2 * b') (M := 2 * u + 2) (htwo hG hG.le) hSap hW hδ (by linarith) (by omega)
    exact inv _ (ap_one_sub hW hδ (by linarith) (by linarith) (by linarith) h3 (by omega)) hP
  have hX := htwo hG1 hG2.le
  have hcL := ap_band_mul (v := 2 * b') (M := 2 * u + 2) hX hSap hW hδ (by linarith) (by omega)
  have hcR := ap_band_mul (v := 2 * b') (M := 2 * u + 2) hSap hX hW hδ (by linarith) (by omega)
  refine ⟨⟨hres G₁ hG1 h1, hres G₂ hG2 h2, ?_, ?_⟩, hX⟩
  · exact inv _ (ap_one_sub hW hδ (by linarith) (by linarith) (by linarith) hcL (by omega)) hL
  · exact inv _ (ap_one_sub hW hδ (by linarith) (by linarith) (by linarith) hcR (by omega)) hR

/-- The grid average has range `b_𝒬`. -/
lemma rng_cellAverage (𝒢 : Finpartition Λ) : Rng id (M3.gridDiameter 𝒢 : ℝ) (cellAverage 𝒢) := by
  intro x y hxy
  have h1 : 𝒢.part x.1 = 𝒢.part y.1 := by
    by_contra h
    exact hxy (ite_eq_right h)
  have hx : x.1 ∈ 𝒢.part x.1 := 𝒢.mem_part x.2
  have hy : y.1 ∈ 𝒢.part x.1 := h1 ▸ 𝒢.mem_part y.2
  have h2 : supDist x.1 y.1 ≤ M3.gridDiameter 𝒢 := by
    have h3 : supDist x.1 y.1 ≤ (𝒢.part x.1).sup fun x' => (𝒢.part x.1).sup fun y => supDist x' y :=
      le_trans (Finset.le_sup (f := fun y => supDist x.1 y) hy)
        (Finset.le_sup (f := fun x' => (𝒢.part x.1).sup fun y => supDist x' y) hx)
    exact h3.trans (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y) (𝒢.part_mem.2 x.2))
  exact Nat.cast_le.2 h2

/-- The transform is itself a band matrix. -/
lemma rng_transformT {Q : Matrix Λ Λ ℂ} {d : ℝ} (hd : 0 ≤ d) (hQ : Rng id d Q) (τ : ℝ) (Δ vStar : ℂ) (v : Λ → ℂ) :
    Rng id d (transformT Q τ Δ vStar v) := by
  have h0 : Rng id 0 (Matrix.diagonal fun x => v x - vStar) := by
    intro x y hxy
    have : x = y := by
      by_contra h
      exact hxy (Matrix.diagonal_apply_ne _ h)
    rw [this, id_eq, QD.Lib.Walk.supDist_self, Nat.cast_zero]
  have h1 := Rng.mul (v := d) h0 hQ (zero_add d).le
  exact (Rng.one hd).add (h1.smul _)

/-- `|κ| ≤ 1/c` and `|α| ≤ 1 + 1/c`. -/
lemma transform_bounds {Δ vs : ℂ} {τ c₀ : ℝ} (hc₀ : 0 < c₀) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ.re) (hvsre : c₀ ≤ vs.re)
    (hvs : ‖vs‖ ≤ 1) (hden : Δ + τ * vs ≠ 0) :
    ‖kappa τ Δ vs‖ ≤ c₀⁻¹ ∧ ‖alphaTau τ Δ vs‖ ≤ 1 + c₀⁻¹ := by
  have hκ : ‖kappa τ Δ vs‖ ≤ c₀⁻¹ := by
    rw [kappa, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ]
    rcases hτ.eq_or_lt with h | h
    · rw [← h, zero_div]
      exact inv_nonneg.2 hc₀.le
    have h1 : τ * c₀ ≤ ‖Δ + τ * vs‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.re_ofReal_mul]
      exact le_add_of_nonneg_of_le hΔ (mul_le_mul_of_nonneg_left hvsre hτ)
    rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos h hc₀) h1), inv_mul_eq_div, le_div_iff₀ hc₀]
    exact h1
  refine ⟨hκ, ?_⟩
  have e : alphaTau τ Δ vs = 1 - kappa τ Δ vs * vs := by
    rw [alphaTau, kappa, div_mul_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_self hden]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have h1 := mul_le_mul hκ hvs (norm_nonneg _) (inv_nonneg.2 hc₀.le)
  linarith

end QD.Lib.Locality
