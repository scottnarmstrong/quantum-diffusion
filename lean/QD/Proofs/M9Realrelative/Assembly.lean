module

public import QD.Proofs.M9Realrelative.Diff
public import QD.Proofs.M9Realrelative.Step1
public import QD.Lib.CoordHerm
public import QD.Lib.CoordSymmetry
public import QD.Lib.NoiseCore
public import QD.Lib.Resolvent
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.CellAverage
public import QD.Lib.LocalizedTranspose

/-!
# Lemma 14.22, Step 1: the two differences on the good set

On the good set the real difference and the mixed difference have zero sums, negligible
entries beyond `J^{1+γ₄}`, are transposed by conjugation of the input, and change only locally under the independent
replacements. Lemma 14.13 then bounds them.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.PairIncrement QD.Lib.CoordSymmetry QD.Lib.CoordLaw
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal NNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Localization -/

lemma isLocalizedWithin_sub {A : Finset (Fin 3 → ℤ)} {a b : ℝ} {X Y : Matrix Λ Λ ℂ} (hX : IsLocalizedWithin A a X)
    (hY : IsLocalizedWithin A b Y) : IsLocalizedWithin A (a + b) (X - Y) := by
  unfold IsLocalizedWithin at *
  rw [matOpNorm_eq_norm] at *
  have e : X - Y - restrictSites A (X - Y) = (X - restrictSites A X) - (Y - restrictSites A Y) := by
    ext i j
    simp only [restrictSites, Matrix.sub_apply, of_apply]
    split_ifs <;> ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add hX hY)

lemma isLocalizedWithin_mono {A : Finset (Fin 3 → ℤ)} {a b : ℝ} {X : Matrix Λ Λ ℂ} (hX : IsLocalizedWithin A a X)
    (h : a ≤ b) : IsLocalizedWithin A b X :=
  le_trans hX h

/-! ### The deterministic properties on the good set -/

/-- What the deterministic properties use of the lengths. -/
structure Env (S : Matrix Λ Λ ℝ) (cf : Cond) (𝒢 : Finpartition Λ) (J : ℝ) (n : ℕ) (γ₄ Cf N₀ : ℝ) : Prop
    extends Walk S cf J where
  side : IsCubeOfSide Λ n
  two : (2 : ℝ) ≤ n
  many : 150 ≤ N₀
  cells : ∀ x y : Λ, cellAverage 𝒢 x y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ J
  range : 1 ≤ J ^ (1 + γ₄)
  tails : ∀ T X : Matrix Λ Λ ℂ, ‖T‖ ≤ Cf → QD.Lib.Approx.Rng id J T → ‖(tauOf J : ℂ) • X‖ ≤ Cf →
    IsUnit (1 + (tauOf J : ℂ) • (X * (1 - cplx S))) → ‖(1 + (tauOf J : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ Cf →
    (∀ x y : Λ, J ^ (1 + γ₄ / 4) < (supDist x.1 y.1 : ℝ) → ‖X x y‖ ≤ (n : ℝ) ^ (-300 : ℝ)) →
    ∀ x y : Λ, J ^ (1 + γ₄) < (supDist x.1 y.1 : ℝ) →
      ‖comparisonC T (transfer S (tauOf J) X) x y‖ ≤ (n : ℝ) ^ (-101 : ℝ)

variable {S : Matrix Λ Λ ℝ} {cf : Cond} {𝒢 : Finpartition Λ} {J E Cf N₀ γ₄ : ℝ} {n : ℕ}
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma norm_block_le_of_tails {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {r ε : ℝ} (h : BlockTailsAtMost r ε G) (x y : Λ)
    (hxy : r < (supDist x.1 y.1 : ℝ)) : matOpNorm (block G x y) ≤ ε := by
  refine le_trans (le_trans ?_ (le_ciSup (f := fun x : Λ => ∑ y ∈ Finset.univ.filter
    (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y)) (Finite.bddAbove_range _) x)) h.1
  refine Finset.single_le_sum (f := fun y => matOpNorm (block G x y)) (fun z _ => ?_)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩)
  rw [matOpNorm]
  exact norm_nonneg _

/-- The two-resolvent matrix of the adjoint pair is small far from the diagonal. -/
lemma Xmat_tail (hM : 1 ≤ M) (hn : 1 ≤ (n : ℝ)) (hN : 150 ≤ N₀) {r : ℝ} {z z' : ℂ} {g g' : Λ → ℂ}
    (h : BlockTailsAtMost r ((n : ℝ) ^ (-N₀)) (shiftedResolvent H S (timeOf J) z g))
    (h' : BlockTailsAtMost r ((n : ℝ) ^ (-N₀)) (shiftedResolvent H S (timeOf J) z' g')) (x y : Λ)
    (hxy : r < (supDist x.1 y.1 : ℝ)) : ‖Xmat S J H z z' g g' x y‖ ≤ (n : ℝ) ^ (-300 : ℝ) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set c : ℝ := (n : ℝ) ^ (-N₀) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hn0.le _
  set G := shiftedResolvent H S (timeOf J) z g with hG
  set G' := shiftedResolvent H S (timeOf J) z' g' with hG'
  have h1 := QD.Lib.NoiseCore.blockSq_le_sq G x y hM (norm_block_le_of_tails h x y hxy)
  have h2 := QD.Lib.NoiseCore.blockSq_le_sq G' x y hM (norm_block_le_of_tails h' x y hxy)
  have e : QD.Lib.Resolvent.blockSq G'ᴴ y x = QD.Lib.Resolvent.blockSq G' x y := by
    unfold QD.Lib.Resolvent.blockSq
    rw [Finset.sum_comm]
    simp only [conjTranspose_apply, norm_star]
  have h3 := QD.Lib.Resolvent.norm_twoRes_le G G'ᴴ x y
  rw [e] at h3
  refine le_trans h3 (le_trans (mul_le_mul ((Real.sqrt_le_left hc0).2 h1) ((Real.sqrt_le_left hc0).2 h2)
    (Real.sqrt_nonneg _) hc0) ?_)
  rw [hc, ← Real.rpow_add hn0]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma rng_transform (hJ : 0 ≤ J) (hcells : ∀ x y : Λ, cellAverage 𝒢 x y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ J)
    (τ : ℝ) (Δ vs : ℂ) (v : Λ → ℂ) : QD.Lib.Approx.Rng id J (transformT (cellAverage 𝒢) τ Δ vs v) := by
  intro x y h
  rcases eq_or_ne x y with rfl | hxy
  · rw [id_eq, QD.Lib.Walk.supDist_self, Nat.cast_zero]
    exact hJ
  refine hcells x y fun h0 => h ?_
  rw [transformT, Matrix.add_apply, Matrix.one_apply_ne hxy, Matrix.smul_apply, Matrix.diagonal_mul, h0, mul_zero,
    smul_zero, add_zero]

/-- The entries of `𝒞` beyond `J^{1+γ₄}` are negligible. -/
lemma Env.Cmat_tail (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 1 ≤ M) {z z' : ℂ}
    (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z z' (gsel S J z H) (gsel S J z' H)) (x y : Λ)
    (hxy : J ^ (1 + γ₄) < (supDist x.1 y.1 : ℝ)) :
    ‖Cmat S (cellAverage 𝒢) J H z z' x y‖ ≤ (n : ℝ) ^ (-101 : ℝ) := by
  have hJ0 : 0 ≤ J := le_trans zero_le_one h.large
  obtain ⟨h1, h2, ⟨hT, hX, hu, hV⟩, -⟩ := hb
  rw [matOpNorm_eq_norm] at hT hX hV
  refine h.tails _ _ hT ?_ hX hu hV (fun x y hxy => ?_) x y hxy
  · exact rng_transform hJ0 h.cells _ _ _ _
  · exact Xmat_tail hM (le_trans one_le_two h.two) h.many h1.2.2.2.2.2 h2.2.2.2.2.2 x y hxy

lemma Amat_apply_ne (𝒬 : Matrix Λ Λ ℂ) (z z' : ℂ) {x y : Λ} (h : x ≠ y) : Amat S 𝒬 J H z z' x y = 0 := by
  rw [Amat, Matrix.smul_apply, diagonal_apply_ne _ h, smul_zero]

lemma Env.tail_two (h : Env S cf 𝒢 J n γ₄ Cf N₀) :
    (n : ℝ) ^ (-101 : ℝ) + (n : ℝ) ^ (-101 : ℝ) ≤ (n : ℝ) ^ (-100 : ℝ) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le two_pos h.two
  have e : (n : ℝ) ^ (-100 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-101 : ℝ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    norm_num
  rw [e, ← two_mul]
  exact mul_le_mul_of_nonneg_right h.two (Real.rpow_nonneg hn0.le _)

lemma Env.tail_Dreal (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 1 ≤ M)
    (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H)) (x y : Λ)
    (hxy : J ^ (1 + γ₄) < (supDist x.1 y.1 : ℝ)) :
    ‖Dreal S (cellAverage 𝒢) J E H x y‖ ≤ (n : ℝ) ^ (-100 : ℝ) := by
  have h1 := h.Cmat_tail hM hb x y hxy
  have h2 := h.Cmat_tail hM hb y x (by rwa [QD.Lib.SupDist.supDist_comm])
  rw [Dreal, Matrix.sub_apply, transpose_apply]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans h.tail_two)

lemma Env.tail_Dmix (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 1 ≤ M) {z₁ z₂ : ℂ}
    (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H))
    (hb' : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H)) (x y : Λ)
    (hxy : J ^ (1 + γ₄) < (supDist x.1 y.1 : ℝ)) :
    ‖Dmix S (cellAverage 𝒢) J E z₁ z₂ H x y‖ ≤ (n : ℝ) ^ (-100 : ℝ) := by
  have hne : x ≠ y := by
    rintro rfl
    rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
    linarith [h.range]
  rw [Dmix, Matrix.sub_apply, Matrix.sub_apply, Amat_apply_ne _ _ _ hne, sub_zero]
  exact (norm_sub_le _ _).trans ((add_le_add (h.Cmat_tail hM hb' x y hxy) (h.Cmat_tail hM hb x y hxy)).trans h.tail_two)

lemma Env.transpose_Dreal (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 0 < M) (hH : H.IsHermitian)
    (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H)) :
    Dreal S (cellAverage 𝒢) J E Hᵀ = (Dreal S (cellAverage 𝒢) J E H)ᵀ := by
  obtain ⟨e, -⟩ := h.toWalk.transpose hM hH hb
  rw [Dreal, Dreal, e, transpose_sub, transpose_transpose]

lemma Env.transpose_Dmix (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 0 < M) (hH : H.IsHermitian) {z₁ z₂ : ℂ}
    (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H))
    (hb' : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H)) :
    Dmix S (cellAverage 𝒢) J E z₁ z₂ Hᵀ = (Dmix S (cellAverage 𝒢) J E z₁ z₂ H)ᵀ := by
  obtain ⟨e, -⟩ := h.toWalk.transpose hM hH hb
  obtain ⟨e', eA⟩ := h.toWalk.transpose hM hH hb'
  have hA : (Amat S (cellAverage 𝒢) J H z₁ z₂)ᵀ = Amat S (cellAverage 𝒢) J H z₁ z₂ := by
    rw [Amat, transpose_smul, diagonal_transpose]
  rw [Dmix, Dmix, e, e', eA, transpose_sub, transpose_sub, hA]

/-- The sums of the mixed difference vanish. -/
lemma Env.zero_Dmix (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hsums : QD.M9SumsClaim.Stmt) (hts : QD.M1TransfersumsClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) (hc : ∀ x j, cstar ≤ cf x j)
    (hH : H.IsHermitian) (hE : |E| < 2) {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (hm₁ : 0 < (mOf z₁).im)
    (hm₂ : 0 < (mOf z₂).im) (hb : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H))
    (hb' : Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H)) :
    Dmix S (cellAverage 𝒢) J E z₁ z₂ H *ᵥ (fun _ => 1) = 0 ∧
      (Dmix S (cellAverage 𝒢) J E z₁ z₂ H)ᵀ *ᵥ (fun _ => 1) = 0 := by
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h.large) _
  have es : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hsolve : ∀ z : ℂ, 0 < z.im → M4.IsStabilityBranch H S (timeOf J) z (gsel S J z H) →
      SolvesShifted H S (timeOf J) z (gsel S J z H) := by
    intro z hz hbr
    rcases hbr with hu | ⟨h0, -⟩
    · exact hu.2.1
    · exact absurd h0 hz.ne'
  have hward := wardPair (J := J) (hsolve z₁ hz₁ hb'.1.1) (hsolve z₂ hz₂ hb'.2.1.1) hH
  have hu := hb'.2.2.1.2.2.1
  have hΔ : specGap z₁ (conj z₂) + tauOf J * vStarPair (mOf z₁) (conj (mOf z₂)) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have e1 : (specGap z₁ (conj z₂)).re = (z₁.im + z₂.im) / 2 := by
      simp [specGap, Complex.div_re, Complex.normSq_apply]
      ring
    have e2 : (vStarPair (mOf z₁) (conj (mOf z₂))).re = ((mOf z₁).im + (mOf z₂).im) / 2 := by
      simp [vStarPair, Complex.div_re, Complex.normSq_apply]
      ring
    rw [Complex.add_re, Complex.re_ofReal_mul, e1, e2, Complex.zero_re] at h1
    have h2 := mul_pos hτ (show 0 < ((mOf z₁).im + (mOf z₂).im) / 2 by linarith)
    linarith
  have h𝒬 : cellAverage 𝒢 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := QD.Lib.cellAverage_mulVec_one 𝒢
  have key := hts cstar hc0 hc1 Λ hbox cf hc h.degree (cellAverage 𝒢) h𝒬 (tauOf J) hτ _ _ hΔ
    (traceGap (gsel S J z₁ H) (fun x => conj (gsel S J z₂ H x))) (Xmat S J H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H))
  simp only [← h.walk] at key
  obtain ⟨-, -, -, hr, hr', -⟩ := key hward hu
  have hC : Cmat S (cellAverage 𝒢) J H z₁ z₂ = comparisonC
      (transformT (cellAverage 𝒢) (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (mOf z₁) (conj (mOf z₂)))
        (traceGap (gsel S J z₁ H) (fun x => conj (gsel S J z₂ H x))))
      (transfer S (tauOf J) (Xmat S J H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H))) := by
    rw [Cmat, Tmat, pairT, es]
  have hA : Amat S (cellAverage 𝒢) J H z₁ z₂ *ᵥ (fun _ => 1) =
      alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (mOf z₁) (conj (mOf z₂))) •
        ((transformT (cellAverage 𝒢) (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (mOf z₁) (conj (mOf z₂)))
          (traceGap (gsel S J z₁ H) (fun x => conj (gsel S J z₂ H x))))ᵀ *ᵥ fun _ => 1) := by
    rw [Amat, Tmat, pairT, es, smul_mulVec]
    congr 1
    funext x
    rw [mulVec_diagonal, mul_one]
  have hAT : (Amat S (cellAverage 𝒢) J H z₁ z₂)ᵀ = Amat S (cellAverage 𝒢) J H z₁ z₂ := by
    rw [Amat, transpose_smul, diagonal_transpose]
  obtain ⟨h0, h0', -⟩ := h.toWalk.sums_real hsums hc0 hc1 hbox hc hH hE hb.1
  constructor
  · rw [Dmix, sub_mulVec, sub_mulVec, h0, sub_zero, hA, hC, hr, sub_self]
  · rw [Dmix, transpose_sub, transpose_sub, sub_mulVec, sub_mulVec, h0', sub_zero, hAT, hA, hC, hr', sub_self]

/-! ### The bound of a difference -/

/-- **Step 1 for a difference.** A measurable function of the input, with zero sums, negligible far entries and the symmetry
under conjugation on a good set of inputs, which changes only locally under replacement, is bounded by Lemma 14.13. -/
theorem diff_bound {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → CubeDirection Λ M → ℝ} {t : ℝ≥0} (hw : Measurable w) (hmap : P.map w = coordLaw Λ M t)
    {Φ : Matrix Λ Λ ℂ} {Pgrp : Finpartition Λ} (hn : 1 ≤ n) (hΛ : IsCubeOfSide Λ n) {R r Cμ c₁₀₀ C D' Dout μ : ℝ}
    (hRel : RelativeAt P w Φ Pgrp n R r Cμ 7 c₁₀₀ C D' Dout) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Cμ) (hc : 3 ≤ c₁₀₀)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) (Δ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix Λ Λ ℂ)
    (hGm : MeasurableSet {v : CubeDirection Λ M → ℝ | G (coordMatrix S v)})
    (hΔm : MeasM fun v : CubeDirection Λ M → ℝ => Δ (coordMatrix S v))
    (hzero : ∀ H, H.IsHermitian → G H → Δ H *ᵥ (fun _ => 1) = 0 ∧ (Δ H)ᵀ *ᵥ (fun _ => 1) = 0)
    (htail : ∀ H, H.IsHermitian → G H → ∀ x y : Λ, R < supDist x.1 y.1 → ‖Δ H x y‖ ≤ (n : ℝ) ^ (-100 : ℝ))
    (htr : ∀ H, H.IsHermitian → G H → Δ Hᵀ = (Δ H)ᵀ)
    (Ev : Set Ω) (hEv : ∀ ω ∈ Ev, G (coordMatrix S (w ω)) ∧ ‖Δ (coordMatrix S (w ω))‖ ≤ μ ∧
      G (coordMatrix S (w ω))ᵀ ∧ ‖Δ (coordMatrix S (w ω))ᵀ‖ ≤ μ)
    (hPEv : P Evᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')))
    (hloc : (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, G (coordMatrix S (w ωω.1)) →
        G (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) → IsLocalizedWithin (enlargeSites Λ Q r)
          (7 * (n : ℝ) ^ (-100 : ℝ)) (Δ (coordMatrix S (w ωω.1)) -
            Δ (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))))} ≤
      ENNReal.ofReal (4 * (n : ℝ) ^ (c₁₀₀ - D'))) :
    P {ω | ω ∈ Ev ∧ ¬ relNorm Φ (Δ (coordMatrix S (w ω))) ≤ ENNReal.ofReal (C * μ + 2 * (n : ℝ) ^ (-10 : ℝ))} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  set B : Set (CubeDirection Λ M → ℝ) := {v | G (coordMatrix S v) ∧ ‖Δ (coordMatrix S v)‖ ≤ μ} with hB
  have hD : GoodDiff B (fun v => Δ (coordMatrix S v)) n R μ := by
    refine ⟨?_, hΔm, fun v hv => hzero _ (QD.Lib.CoordHerm.coordMatrix_herm S v) hv.1, fun v hv => ?_,
      fun v hv => htail _ (QD.Lib.CoordHerm.coordMatrix_herm S v) hv.1, fun v hv _ => ?_⟩
    · have hn' := measurable_matOpNorm hΔm
      have e : B = {v | G (coordMatrix S v)} ∩ {v | matOpNorm (Δ (coordMatrix S v)) ≤ μ} := by
        ext v
        simp only [hB, Set.mem_ofPred_eq, Set.mem_inter_iff, matOpNorm_eq_norm]
      rw [e]
      exact hGm.inter (measurableSet_le hn' measurable_const)
    · rw [matOpNorm_eq_norm]
      exact hv.2
    · rw [coordMatrix_sigma]
      exact htr _ (QD.Lib.CoordHerm.coordMatrix_herm S v) hv.1
  refine step1 hw hmap hn hΛ hRel hD hμ0 hμ hc Ev (fun ω hω => ?_) hPEv ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hEv ω hω
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [hB, Set.mem_ofPred_eq, coordMatrix_sigma]
    exact ⟨h3, h4⟩
  · refine le_trans (measure_mono ?_) hloc
    intro ωω h h'
    exact h fun Q hQ h1 h2 => h' Q hQ h1.1 h2.1

end QD.M9Realrelative
