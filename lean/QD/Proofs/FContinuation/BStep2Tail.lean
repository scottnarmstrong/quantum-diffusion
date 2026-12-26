module

public import QD.Proofs.FContinuation.CMart
public import QD.Lib.Ito
public import QD.Lib.Lattice
public import QD.Lib.MatrixNorms
public import QD.Defs.M3.Increments
public import QD.Lib.Walk

/-!
# Proposition 11.5, Step 2: the anchored tails by the maximal inequality

Source: ("For a list of `k` entries with stopped drift and Euclidean norm of the noise coefficients at
most `b`, the scalar maximal inequality bounds their integrals by `Cb(1 + √(log(2k) + w))`, except on an event of probability at
most `e^{-w}`"; "allowing `Ch_0^4` roots per box and `Ch_0^2` directions per root"). The entries in a set `Q` of pairs are read
off the masked matrix `maskL Q Z` (a real linear map, so the masked martingale part of a group increment is again an Itô
integral). Only the directions of the roots of the group enter its noise, and a masked coefficient with entries at most `ε` has
squared norm at most `|Q| ε²` (`norm_sq_maskL_le`), so the variance is at most `|dirs of the group| |Q| ε²`: block-local counts.
`maximal_on_event` bounds the masked martingale by `u` except with probability `2|Λ| exp(-u²/(2v₀))`; the stopped drift, with
entries at most `ε_D` on `Q`, adds at most `ε_D (s_b - s_a)` to each entry (`tail_masked`). The list of entries is handled at once
through the operator norm of the masked matrix (`QD.Lib.Walk.norm_entry_le_norm`), with the same exponent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.RegularStop

section Mask

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The matrix `Z` restricted to the pairs of `Q` (zero elsewhere), a real linear map. -/
noncomputable def maskL (Q : Finset (σ × σ)) : Matrix σ σ ℂ →ₗ[ℝ] Matrix σ σ ℂ where
  toFun Z := Matrix.of fun x y => if (x, y) ∈ Q then Z x y else 0
  map_add' A B := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r A := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype σ] in
lemma maskL_apply (Q : Finset (σ × σ)) (Z : Matrix σ σ ℂ) (x y : σ) :
    maskL Q Z x y = if (x, y) ∈ Q then Z x y else 0 := rfl

/-- The variance of a family is at most the sum of the squared norms. -/
lemma familyVariance_le_sum_sq {ι : Type*} [Fintype ι] (B : ι → Matrix σ σ ℂ) :
    familyVariance B ≤ ∑ i, ‖B i‖ ^ 2 := by
  have h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ ∑ i, ‖B i‖ ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose, sq])
  have h2 : ‖∑ i, (B i)ᴴ * B i‖ ≤ ∑ i, ‖B i‖ ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose, sq])
  exact max_le h1 h2

/-- A matrix masked to `Q` with entries at most `ε` on `Q` has squared operator norm at most `|Q| ε²`. -/
lemma norm_sq_maskL_le (Q : Finset (σ × σ)) {A : Matrix σ σ ℂ} {ε : ℝ} (h : ∀ p ∈ Q, ‖A p.1 p.2‖ ≤ ε) :
    ‖maskL Q A‖ ^ 2 ≤ Q.card * ε ^ 2 := by
  refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans ?_
  have e : ∑ i, ∑ j, ‖maskL Q A i j‖ ^ 2 = ∑ p ∈ Q, ‖A p.1 p.2‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖maskL Q A i j‖ ^ 2), ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (· ∈ Q)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun p => p ∉ Q) fun p hp => by
      simp [maskL_apply, (Finset.mem_filter.1 hp).2], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun p hp => by simp [maskL_apply, hp]
  rw [e]
  calc ∑ p ∈ Q, ‖A p.1 p.2‖ ^ 2 ≤ ∑ _p ∈ Q, ε ^ 2 :=
        Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (h p hp) 2
    _ = Q.card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

end Mask

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A direction is determined by its root, two orbital indices and a flag. -/
def dirCode : CubeDirection Λ M → Root Λ × (Fin M × Fin M × Bool)
  | .inl (x, a) => (.inl x, a, a, false)
  | .inr (.inl (p, r)) => (.inl p.1.1, p.1.2.1, p.1.2.2, r)
  | .inr (.inr (b, a, a', r)) => (.inr b, a, a', r)

lemma dirCode_fst (ι : CubeDirection Λ M) : (dirCode ι).1 = ι.root := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;> rfl

lemma dirCode_injective : Function.Injective (dirCode (Λ := Λ) (M := M)) := by
  intro ι ι' h
  rcases ι with ⟨x, a⟩ | ⟨⟨p, hp⟩, r⟩ | ⟨b, a, a', r⟩ <;> rcases ι' with ⟨x', c⟩ | ⟨⟨p', hp'⟩, r'⟩ | ⟨b', c, c', r'⟩ <;>
    simp only [dirCode, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
  · rw [h.1, h.2.1]
  · exact absurd hp' (by rw [← h.2.1, ← h.2.2.1]; exact lt_irrefl _)
  · exact absurd hp (by rw [h.2.1, h.2.2.1]; exact lt_irrefl _)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have : p = p' := Prod.ext h1 (Prod.ext h2 h3)
    subst this h4
    rfl
  · obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4
    rfl

/-- The directions of the roots of `𝒮` number at most `2M²|𝒮|`. -/
lemma card_dirs_le (𝒮 : Finset (Root Λ)) [DecidablePred fun ι : CubeDirection Λ M => ι.root ∈ 𝒮] :
    ((Finset.univ.filter fun ι : CubeDirection Λ M => ι.root ∈ 𝒮).card : ℝ) ≤ 𝒮.card * (2 * M ^ 2) := by
  have h1 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun ι : CubeDirection Λ M => ι.root ∈ 𝒮)
    (t := 𝒮 ×ˢ (Finset.univ : Finset (Fin M × Fin M × Bool))) dirCode
    (fun ι hι => Finset.mem_product.2 ⟨by rw [dirCode_fst]; exact (Finset.mem_filter.1 hι).2, Finset.mem_univ _⟩)
    dirCode_injective.injOn
  rw [Finset.card_product, Finset.card_univ] at h1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  calc _ ≤ ((𝒮.card * (M * (M * 2)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := by push_cast; ring

/-- The stopped drift adds at most `ε (s_b - s_a)` to an entry. -/
lemma norm_drift_entry_le {D : ℝ≥0 → Matrix Λ Λ ℂ} {sa t sb σ₀ : ℝ≥0} (ht : sa ≤ t) (htb : t ≤ sb)
    {ε : ℝ} (hε : 0 ≤ ε) {x y : Λ} (hD : ∀ u, sa ≤ u → u ≤ t → u ≤ σ₀ → ‖D u x y‖ ≤ ε) :
    ‖M3.matTimeIntegral (fun u => if u ≤ σ₀ then D u else 0) sa t x y‖ ≤ ε * ((sb : ℝ) - sa) := by
  simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
  have hb : ∀ s ∈ Set.uIoc (sa : ℝ) (t : ℝ),
      ‖(if s.toNNReal ≤ σ₀ then D s.toNNReal else 0) x y‖ ≤ ε := by
    intro s hs
    rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 ht)] at hs
    have hs0 : (0 : ℝ) ≤ s := (sa.2).trans hs.1.le
    split_ifs with h
    · refine hD _ ?_ ?_ h
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
        exact hs.1.le
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
        exact hs.2
    · simpa using hε
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hε
  have h1 : (sa : ℝ) ≤ t := ht
  have h2 : (t : ℝ) ≤ sb := NNReal.coe_le_coe.2 htb
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **The masked entries of a group increment by the maximal inequality**, with the counts of the group: the variance is at
most `2M²|𝒮| |Q| ε²` and the drift adds `ε_D (s_b - s_a)`. -/
theorem tail_masked (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ Wl)
    {𝒮 : Finset (Root Λ)} {sa sb : ℝ≥0} (hab : sa ≤ sb) {σ' : Ω → ℝ≥0} (hσb : ∀ ω, σ' ω ≤ sb)
    {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {D : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : M3.IsGroupIncrement P ℱ (fun ι => Wl ι.toLattice) 𝒮 sa σ' N D I)
    (E : Set Ω) {T : Ω → ℝ≥0} (hT : ∀ ω, T ω ≤ σ' ω) (Q : Finset (Λ × Λ)) {ε εD u v₀ : ℝ} (hε : 0 ≤ ε) (hεD : 0 ≤ εD)
    (hu : 0 < u) (hv0 : 0 < v₀)
    (hv : (𝒮.card : ℝ) * (2 * M ^ 2) * (Q.card * ε ^ 2) * ((sb : ℝ) - sa) ≤ v₀)
    (hN : ∀ ω ∈ E, ∀ ι t, ι.root ∈ 𝒮 → sa < t → t ≤ T ω → ∀ p ∈ Q, ‖N ι t ω p.1 p.2‖ ≤ ε)
    (hD : ∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ T ω → ∀ p ∈ Q, ‖D t ω p.1 p.2‖ ≤ εD)
    (A : Set Ω) (hA : MeasurableSet[ℱ sa] A) :
    P (A ∩ E ∩ {ω | ∃ t, sa ≤ t ∧ t ≤ T ω ∧ ∃ p ∈ Q, u + εD * ((sb : ℝ) - sa) < ‖I t ω p.1 p.2‖}) ≤
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u ^ 2) / (2 * v₀))) * P A := by
  classical
  have : IsProbabilityMeasure P := hW.1
  -- the regularized family
  obtain ⟨N', -, hN'0, hW₂, -, -⟩ := exists_regular haug hrc hW
  have hW₂c : IsBrownianFamily P (filt₂ P ℱ) (fun ι : CubeDirection Λ M => fun t => N'ᶜ.indicator (Wl ι.toLattice t)) :=
    QD.Lib.ItoTools.brownian_subfamily hW₂ QD.Lib.toLattice_injective
  have hWW : ∀ᵐ ω ∂P, ∀ (ι : CubeDirection Λ M) t, N'ᶜ.indicator (Wl ι.toLattice t) ω = Wl ι.toLattice t ω := by
    filter_upwards [ae_indicator_eq (W := Wl) hN'0] with ω hω ι t
    exact hω ι.toLattice t
  obtain ⟨Mart, hMart, hIeq⟩ := hI
  have hMm := QD.Lib.Ito.isItoIntegral_linearMap hMart (maskL Q)
  have hB0 : ∀ (ι : CubeDirection Λ M) (t : ℝ≥0) (ω : Ω), t ≤ sa →
      maskL Q (if ι.root ∈ 𝒮 ∧ sa < t ∧ t ≤ σ' ω then N ι t ω else 0) = 0 := by
    intro ι t ω ht
    rw [ite_eq_right fun h => (not_lt.2 ht) h.2.1, map_zero]
  set β : ℝ := (𝒮.card : ℝ) * (2 * M ^ 2) * (Q.card * ε ^ 2) with hβdef
  have hβ : 0 ≤ β := by positivity
  have hE : ∀ ω ∈ E, ∀ t, sa < t → t ≤ T ω →
      familyVariance (fun ι => maskL Q (if ι.root ∈ 𝒮 ∧ sa < t ∧ t ≤ σ' ω then N ι t ω else 0)) ≤ β := by
    intro ω hω t h1 h2
    refine (familyVariance_le_sum_sq _).trans ?_
    have e : ∑ ι, ‖maskL Q (if ι.root ∈ 𝒮 ∧ sa < t ∧ t ≤ σ' ω then N ι t ω else 0)‖ ^ 2 =
        ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root ∈ 𝒮),
          ‖maskL Q (if ι.root ∈ 𝒮 ∧ sa < t ∧ t ≤ σ' ω then N ι t ω else 0)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ι _ => ?_
      by_cases h : ι.root ∈ 𝒮 <;> simp [h]
    rw [e]
    calc _ ≤ ∑ _ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root ∈ 𝒮), (Q.card : ℝ) * ε ^ 2 :=
          Finset.sum_le_sum fun ι _ => norm_sq_maskL_le Q fun p hp => by
            split_ifs with hc
            · exact hN ω hω ι t hc.1 h1 h2 p hp
            · simpa using hε
      _ ≤ β := by
          rw [Finset.sum_const, nsmul_eq_mul, hβdef]
          exact mul_le_mul_of_nonneg_right (card_dirs_le 𝒮) (by positivity)
  have hmaxE := maximal_on_event hIE hmax hex hW₂c hWW hMm hab hB0 hβ hv hv0 hu E T (fun ω _ => (hT ω).trans (hσb ω)) hE
    A (le_filt₂ P ℱ sa _ hA)
  refine le_trans (measure_mono ?_) (hmaxE.trans (le_of_eq (by congr 2; ring)))
  rintro ω ⟨hωAE, t, h1, h2, p, hp, hlt⟩
  refine ⟨hωAE, t, h1, h2, ?_⟩
  have hd := norm_drift_entry_le (D := fun u => D u ω) (σ₀ := σ' ω) h1 ((h2.trans (hT ω)).trans (hσb ω)) hεD
    (x := p.1) (y := p.2) (fun u hu1 hu2 _ => hD ω hωAE.2 u hu1 (hu2.trans h2) p hp)
  have e := congrArg (fun Z : Matrix Λ Λ ℂ => Z p.1 p.2) (hIeq t ω h1)
  simp only [Matrix.add_apply] at e
  have hM : u < ‖Mart t ω p.1 p.2‖ := by
    have := norm_add_le (Mart t ω p.1 p.2)
      (M3.matTimeIntegral (fun u => if u ≤ σ' ω then D u ω else 0) sa t p.1 p.2)
    rw [← e] at this
    linarith
  calc u < ‖Mart t ω p.1 p.2‖ := hM
    _ = ‖maskL Q (Mart t ω) p.1 p.2‖ := by rw [maskL_apply, ite_eq_left hp]
    _ ≤ ‖maskL Q (Mart t ω)‖ := QD.Lib.Walk.norm_entry_le_norm _ _ _

end QD.FContinuation
