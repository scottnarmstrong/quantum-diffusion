module

public import QD.Defs.M6.Initial
public import QD.Defs.M9.Event
public import QD.Lib.RealFactors
public import QD.Lib.BlockDecay
public import QD.Lib.CrudeMono
public import QD.Lib.SiteFacts
public import QD.Lib.GridBoxCells

/-!
# The real event of Lemma 14.12 from (G1)–(G3) at level `j - 1`

proof of Lemma 14.16: "The block bounds give `‖G_{s_{J_-}}‖ ≤ J_-^{2+ν₀/2}` by the imaginary part of its inverse.
The same-sign comparison and Lemma 5.13 give (14.11), since the root mean square on cells controls `‖T - Id‖`
and the reference inverse in (3.1) is bounded."
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Corrected

open QD.Lib.RealFactors

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conjugate of a Hermitian input is its transpose. -/
lemma entrywiseConj_of_isHermitian {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : H.IsHermitian) :
    entrywiseConj H = Hᵀ := by
  ext p q
  rw [entrywiseConj, Matrix.map_apply, Matrix.transpose_apply, ← h.apply q p]
  rfl

/-- A good input is regular. -/
lemma regular_of_good {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG J E a e : ℝ} {𝒢 : Finpartition Λ} {Z : List ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : Good S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a e H) :
    Regular S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H := by
  obtain ⟨h1, h2, g, h3, h4, -⟩ := h
  exact ⟨h1, h2, g, h3, h4⟩

/-- A positive branch on a nonempty cube needs at least one orbital. -/
lemma one_le_M_of_branch {S : Matrix Λ Λ ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E : ℝ} {g : Λ → ℂ}
    (x : Λ) (h : IsPositiveBranch H S s E g) : 1 ≤ M := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hg : ∀ y, g y = 0 := fun y => by
      rw [h.2.1.2 y, siteTrace]
      simp
    have h0 : (fun y => (g y).im) = 0 := funext fun y => by simp [hg]
    have := h.2.2.1 x
    rw [h0, Matrix.mulVec_zero] at this
    exact absurd this (lt_irrefl 0)
  · exact hM

/-- **The real facts at level `j - 1`.** From (G1)–(G3) at `E` with small `𝖺, 𝖾`: the bounds of the real event of
Lemma 14.12 (with `C_poly = 1`, `C_fac = 7 + 40/(4 - A²)`) and the initial estimate of Definition 10.2 with error `μ`. -/
lemma real_facts (hMR : QD.M1Recover.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA : A < 2) :
    ∃ c₀ Cr : ℝ, 0 < c₀ ∧ 0 < Cr ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢 : Finpartition Λ) (n : ℕ) (E Cpr ν₀ Cemp q₀ γ₃ CG J a e μ ε : ℝ)
      (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      |E| ≤ A → 0 ≤ a → 0 ≤ e → a / (√(4 - A ^ 2) / 2) ≤ 1 / 2 → e + a / (√(4 - A ^ 2) / 2) ≤ c₀ →
      Cr * (e + a / (√(4 - A ^ 2) / 2)) ≤ 1 → e + a / (√(4 - A ^ 2) / 2) ≤ ε →
      (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2 → (M : ℝ) ^ (-Numbers.sameSignExp) ≤ 1 →
      a ≤ μ → e ≤ μ → (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ →
      1 ≤ J → 0 ≤ ν₀ → 2 * J ^ (ν₀ / 2) ≤ J → J ^ (ν₀ / 2) ≤ n → (ellOf J : ℝ) ≤ J → 0 < ellOf J →
      (∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1) →
      IsGridOfLevel (ellOf J) Λ 𝒢 →
      Regular (walkMatrix c Λ) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H →
      M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 E H ∧
      ∃ g : Λ → ℂ,
        H.IsHermitian ∧ IsRangeOne H ∧ IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g ∧
        matOpNorm H ≤ J ∧ matOpNorm (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) ≤ J ^ (3 : ℝ) ∧
        (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ (1 : ℝ)) ∧
        FactorBounds (walkMatrix c Λ) (tauOf J) (7 + 40 / (4 - A ^ 2)) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) ∧
        (relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
            (realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g
              (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
              realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)).toReal +
          matOpNorm (realT (cellAverage 𝒢) (timeOf J) E g - 1) ≤ ε ∧
        relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
            (realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g
              (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
              realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≠ ⊤ := by
  obtain ⟨c₀, Cr, hc₀, hCr, hrec⟩ := recover_branch hMR hc0 hc12 hA
  refine ⟨c₀, Cr, hc₀, hCr, fun Λ hbox c hc hdeg M 𝒢 n E Cpr ν₀ Cemp q₀ γ₃ CG J a e μ ε H hE ha he htv hθc hθC hθε
    hσb hσ1 haμ heμ hσμ hJ1 hν0 h2R hRn hellJ hell0 hprof hgrid hreg => ?_⟩
  obtain ⟨hHerm, hRange, g, hbr, ⟨hcrude, hsame, hdisp⟩, hG2, hfac, hrel, -⟩ := hreg
  obtain ⟨hv0, -, hE4⟩ := msc_im_lower hE hA
  set v₀ := √(4 - A ^ 2) / 2 with hv₀
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hJ0 : 0 < J := by linarith
  set τ := tauOf J with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hsτ : 1 - timeOf J = τ := sub_sub_cancel 1 _
  have hs0 : 0 ≤ timeOf J := by
    have : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    rw [timeOf]
    rw [hτdef, tauOf] at this
    linarith
  have hs1 : timeOf J < 1 := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set S := walkMatrix c Λ with hSdef
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hGdef
  set 𝒬 := cellAverage 𝒢 with h𝒬
  set T := realT 𝒬 (timeOf J) E g with hTdef
  set R := J ^ (ν₀ / 2) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJ0 _
  -- the cells and `‖T - 1‖`
  have hcell : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hell0 hgrid hQ)).1
  have hTn : ‖T - 1‖ ≤ a / v₀ := norm_realT_sub_one_le 𝒢 hs1 hE hA ha hcell
  have hTn1 : ‖T - 1‖ < 1 := by linarith
  have hrel' : relError S τ T (twoRes G Gᴴ) ≤ ENNReal.ofReal e := by
    rw [← hsτ, ← relNorm_real_eq_relError hc' hdeg 𝒢 hs1 hTn1]
    exact hrel
  -- the traces
  have him : ∀ x, R⁻¹ ≤ (g x).im ∧ (g x).im ≤ R := fun x =>
    QD.Lib.SiteFacts.im_g_bounds (one_le_M_of_branch x hbr) hbr.2.1.2 hcrude.2.1 x
  have hRinv : 0 < R⁻¹ := inv_pos.2 hR0
  have hSg : ∀ x, R⁻¹ / 2 ≤ (S *ᵥ fun y => (g y).im) x := by
    intro x
    have h1 : S x x * (g x).im ≤ (S *ᵥ fun y => (g y).im) x := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.single_le_sum (f := fun y => S x y * (g y).im) (fun y _ => mul_nonneg
        (QD.Lib.Walk.walkMatrix_nonneg hc' hdeg x y) (hRinv.le.trans (him y).1)) (Finset.mem_univ x)
    have h2 : 1 / 2 * R⁻¹ ≤ S x x * (g x).im :=
      mul_le_mul (QD.Lib.Walk.half_le_walkMatrix_diag hc' hdeg x) (him x).1 hRinv.le
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (QD.Lib.Walk.half_le_walkMatrix_diag hc' hdeg x))
    linarith
  have himn : ∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) := by
    intro x
    refine ⟨hRinv.trans_le (him x).1, ?_⟩
    rw [Real.rpow_one]
    refine (inv_anti₀ hRinv (him x).1).trans ?_
    rw [inv_inv]
    exact hRn
  have hGn : ‖G‖ ≤ J ^ (3 : ℝ) := by
    have hδ : 0 < τ * (R⁻¹ / 2) := mul_pos hτ (by linarith)
    have h := QD.Lib.BlockDecay.norm_shifted_le hHerm S (timeOf J) (E : ℂ) g hbr.2.1.1 hδ (fun x => by
      rw [Complex.ofReal_im, zero_add, hsτ]
      exact mul_le_mul_of_nonneg_left (hSg x) hτ.le)
    refine h.trans ?_
    have hτJ : τ⁻¹ = J ^ (2 : ℕ) := by
      rw [hτdef, tauOf, Real.rpow_neg hJ0.le, inv_inv, ← Real.rpow_natCast J 2, Nat.cast_ofNat]
    have e1 : (τ * (R⁻¹ / 2))⁻¹ = J ^ (2 : ℕ) * (2 * R) := by
      rw [mul_inv, hτJ, inv_div, div_inv_eq_mul]
    rw [e1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ J 2]
    exact mul_le_mul_of_nonneg_left h2R (pow_nonneg hJ0.le 2)
  -- Lemma 5.13 and the factor bounds
  have hrec' := hrec Λ hbox c hc hdeg M 𝒢 E (timeOf J) e (a / v₀) H g
  dsimp only at hrec'
  rw [← hSdef, ← hGdef, ← h𝒬, ← hTdef, hsτ] at hrec'
  obtain ⟨hK, hFE⟩ := hrec' hE hs0 hs1 hHerm hbr (fun x => (himn x).1) hfac hrel' hTn he
    (div_nonneg ha hv0.le) hθc
  have hpp : (1 - timeOf J) *
      ‖twoRes G G - walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ (M : ℝ) ^ (-Numbers.sameSignExp) := by
    rw [hsτ, hτdef, tauOf]
    exact hsame
  have hfb := factor_bounds (T := T) (Xp := twoRes G Gᴴ) (Xpp := twoRes G G) hc' hdeg hE hA hs0 hs1
    (hTn.trans htv) (by rw [hsτ]; exact hfac) (by rw [hsτ]; exact hK.trans hθC) (by rw [hsτ]; exact hFE.trans hθC)
    hpp hbr.2.2.2 hσb hσ1
  rw [hsτ] at hfb
  have hrelU : relNorm (realU S 𝒬 (timeOf J) E g) (realC S 𝒬 (timeOf J) E g G - realU S 𝒬 (timeOf J) E g) ≤
      ENNReal.ofReal e := hrel
  have hRJ : R ≤ J ^ ν₀ := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  refine ⟨⟨hHerm, hRange, g, hbr, QD.Lib.CrudeMono.crude_mono hcrude hprof hR0 hRJ, fun Q hQ hQb => ?_, ?_, hfac,
    hrel'.trans (ENNReal.ofReal_le_ofReal heμ), fun Q hQ => (hcell Q hQ).trans haμ, fun i => ?_⟩,
    g, hHerm, hRange, hbr, ?_, hGn, himn, hfb, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrelU⟩
  · obtain ⟨lo, hi, hlh, rfl, hside⟩ := hQb
    have h := (hG2 _ hQ ⟨lo, hi, hlh, rfl, fun i => hellJ.trans (hside i)⟩).2
    exact ⟨h.1.trans haμ, h.2.trans haμ⟩
  · rw [distSame, add_zero]
    change τ * ‖_‖ ≤ μ
    rw [hτdef, tauOf]
    exact hsame.trans hσμ
  · exact (hdisp i).trans (by rw [Numbers.displacementBound]; norm_num)
  · exact hcrude.1.trans (by linarith)
  · have h1 := ENNReal.toReal_le_of_le_ofReal he hrelU
    change _ + ‖T - 1‖ ≤ ε
    linarith

end QD.M9Corrected
