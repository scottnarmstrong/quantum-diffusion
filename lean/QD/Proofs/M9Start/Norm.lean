module

public import QD.Defs.M2.Directions
public import QD.Lib.Direction
public import QD.Lib.RangeOne
public import QD.Lib.Lattice
public import QD.Lib.Walk
public import QD.Lib.Schur
public import QD.Lib.Shells
public import QD.Lib.M6Path
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

/-!
# A crude norm bound of the Brownian matrix

Paper: proof of Lemma 14.4 needs the clause `‖H_s‖ ≤ R` of Definition 13.1 with the radius `R`, a power of the
length, which is at least `M`. Each entry is a centred Gaussian of variance at most `1/M`, and a row has at most `27 M`
entries.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix NNReal ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Start

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squares of the entries of the directions at one pair of orbitals add up to `S_{xy}/M`. -/
lemma sum_normSq_direction (c : Cond) (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1) (r t : Λ × Fin M) :
    ∑ ι : CubeDirection Λ M, ‖direction S ι r t‖ ^ 2 = S r.1 t.1 / M := by
  have h1 : ∀ ι : CubeDirection Λ M,
      direction S ι r t * direction S ι t r = ((‖direction S ι r t‖ ^ 2 : ℝ) : ℂ) := by
    intro ι
    have h := (QD.Lib.Direction.isHermitian_direction S ι).apply t r
    rw [← h, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  have h2 : ∑ ι : CubeDirection Λ M, direction S ι r t * direction S ι t r = ((S r.1 t.1 / M : ℝ) : ℂ) := by
    rw [← sum_fiberwise univ CubeDirection.root]
    simp only [QD.Lib.Direction.sum_direction_mul S hS hsymm _ r t t r, and_self, ite_true]
    rw [← sum_div, ← Complex.ofReal_sum, ← Matrix.sum_apply, QD.Lib.Direction.sum_rootMatrix c S hbond]
    push_cast
    rfl
  simp only [h1] at h2
  exact_mod_cast h2

/-- A real combination of independent Brownian values at time `s ≤ 1` is sub-Gaussian. -/
lemma measure_abs_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≤ 1)
    (a : CubeDirection Λ M → ℝ) {v : ℝ≥0} (hv : ∑ ι, a ι ^ 2 ≤ v) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ |∑ ι, a ι * W ι.toLattice s ω|} ≤ 2 * Real.exp (-x ^ 2 / (2 * v)) := by
  obtain ⟨hP, hB, hi, -, -⟩ := hW
  have key : ∀ b : CubeDirection Λ M → ℝ, ∑ ι, b ι ^ 2 ≤ v →
      P.real {ω | x ≤ ∑ ι, b ι * W ι.toLattice s ω} ≤ Real.exp (-x ^ 2 / (2 * v)) := by
    intro b hb
    set d : CubeDirection Λ M → ℝ≥0 := fun ι => .mk (b ι ^ 2) (sq_nonneg _) * s with hd
    have hsub : ∀ ι ∈ (univ : Finset (CubeDirection Λ M)),
        HasSubgaussianMGF (fun ω => b ι * W ι.toLattice s ω) (d ι) P := by
      intro ι _
      have hlaw := gaussianReal_const_mul ((hB ι.toLattice).toIsPreBrownianReal.hasLaw_eval s) (b ι)
      have hm : ∀ u : ℝ, mgf (fun ω => b ι * W ι.toLattice s ω) P u = Real.exp (d ι * u ^ 2 / 2) := by
        intro u
        rw [mgf_gaussianReal hlaw, mul_zero, zero_mul, zero_add]
      refine ⟨fun u => ?_, fun u => (hm u).le⟩
      refine mgf_pos_iff.1 ?_
      rw [hm u]
      exact Real.exp_pos _
    have hind : iIndepFun (fun (ι : CubeDirection Λ M) ω => b ι * W ι.toLattice s ω) P :=
      (hi.precomp QD.Lib.toLattice_injective).comp (fun ι (f : ℝ≥0 → ℝ) => b ι * f s)
        fun _ => (measurable_pi_apply s).const_mul _
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hsub
    have hle : ∑ ι, d ι ≤ v := by
      have h1 : ∀ ι, (d ι : ℝ) ≤ b ι ^ 2 := by
        intro ι
        have h2 : (d ι : ℝ) = b ι ^ 2 * (s : ℝ) := by
          rw [hd]
          rfl
        rw [h2]
        exact mul_le_of_le_one_right (sq_nonneg _) (by exact_mod_cast hs)
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      exact (sum_le_sum fun ι _ => h1 ι).trans hb
    have hv' : HasSubgaussianMGF (fun ω => ∑ ι, b ι * W ι.toLattice s ω) v P := by
      refine ⟨hsum.integrable_exp_mul, fun u => (hsum.mgf_le u).trans (Real.exp_le_exp.2 ?_)⟩
      have : ((∑ ι, d ι : ℝ≥0) : ℝ) ≤ v := NNReal.coe_le_coe.2 hle
      gcongr
    exact hv'.measure_ge_le hx
  have hsub : {ω | x ≤ |∑ ι, a ι * W ι.toLattice s ω|} ⊆
      {ω | x ≤ ∑ ι, a ι * W ι.toLattice s ω} ∪ {ω | x ≤ ∑ ι, -a ι * W ι.toLattice s ω} := by
    intro ω hω
    change x ≤ |∑ ι, a ι * W ι.toLattice s ω| at hω
    rcases le_abs.1 hω with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change x ≤ ∑ ι, -a ι * W ι.toLattice s ω
      simp only [neg_mul, sum_neg_distrib]
      exact h
  have h1 := key a hv
  have h2 := key (fun ι => -a ι) (by simpa only [neg_sq] using hv)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- At most `27 M` orbitals lie within distance one of a site. -/
lemma card_near (x : Λ) : #(univ.filter fun t : Λ × Fin M => supDist x.1 t.1.1 ≤ 1) ≤ 27 * M := by
  set B := box (x.1 - fun _ => ((1 : ℕ) : ℤ)) (x.1 + fun _ => ((1 : ℕ) : ℤ)) with hB
  have h : #(univ.filter fun t : Λ × Fin M => supDist x.1 t.1.1 ≤ 1) ≤ #(B ×ˢ (univ : Finset (Fin M))) := by
    refine card_le_card_of_injOn (fun t => (t.1.1, t.2)) (fun t ht => ?_) ?_
    · have h1 := (mem_filter.1 ht).2
      refine mem_product.2 ⟨(QD.Lib.Shells.mem_box_radius _ _ 1).2 ?_, mem_univ _⟩
      have e : supDist t.1.1 x.1 = supDist x.1 t.1.1 := by
        unfold supDist
        congr 1
        funext i
        omega
      rw [e]
      exact h1
    · rintro ⟨⟨a, ha⟩, i⟩ _ ⟨⟨b, hb⟩, j⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rfl
  rw [card_product, hB, QD.Lib.Shells.card_box_radius, card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

/-- **The norm bound.** The norm of the Brownian matrix at a time `s ≤ 1` exceeds `R` with probability at most
`4 (#Λ M)² exp(-R² / (5832 M))`. -/
lemma measure_norm_hermitianBM {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≤ 1) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {R : ℝ} (hR : 0 ≤ R) :
    P.real {ω | ¬ matOpNorm (hermitianBM (walkMatrix c Λ) W s ω) ≤ R} ≤
      4 * ((#Λ : ℝ) * M) ^ 2 * Real.exp (-R ^ 2 / (5832 * M)) := by
  have hP : IsProbabilityMeasure P := hW.1
  set S := walkMatrix c Λ with hSdef
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1 := by
    intro x y hxy
    rw [hSdef]
    exact ite_eq_right hxy
  have hS1 : ∀ x y, S x y ≤ 1 := by
    intro x y
    rw [← QD.Lib.Walk.walkMatrix_row_sum (cf := c) x]
    exact single_le_sum (fun z _ => hS x z) (mem_univ y)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set a : ℝ := R / (54 * M) with ha
  have ha0 : 0 ≤ a := div_nonneg hR (by positivity)
  set H := fun ω => hermitianBM S W s ω with hH
  set p : ℝ := 4 * Real.exp (-R ^ 2 / (5832 * M)) with hp
  have hentry : ∀ r t : Λ × Fin M, P.real {ω | 2 * a < ‖H ω r t‖} ≤ p := by
    intro r t
    have hv : ∑ ι : CubeDirection Λ M, ‖direction S ι r t‖ ^ 2 ≤ ((M : ℝ≥0)⁻¹ : ℝ≥0) := by
      rw [sum_normSq_direction c S hS hsymm hbond, NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (hS1 _ _)
    have hre : ∑ ι : CubeDirection Λ M, (direction S ι r t).re ^ 2 ≤ ((M : ℝ≥0)⁻¹ : ℝ≥0) := by
      refine le_trans (sum_le_sum fun ι _ => ?_) hv
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have him : ∑ ι : CubeDirection Λ M, (direction S ι r t).im ^ 2 ≤ ((M : ℝ≥0)⁻¹ : ℝ≥0) := by
      refine le_trans (sum_le_sum fun ι _ => ?_) hv
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have e : ∀ ω, H ω r t = ∑ ι : CubeDirection Λ M, (W ι.toLattice s ω : ℂ) * direction S ι r t := by
      intro ω
      change (∑ ι : CubeDirection Λ M, (W ι.toLattice s ω : ℂ) • direction S ι) r t = _
      rw [Matrix.sum_apply]
      rfl
    have hsub : {ω | 2 * a < ‖H ω r t‖} ⊆
        {ω | a ≤ |∑ ι : CubeDirection Λ M, (direction S ι r t).re * W ι.toLattice s ω|} ∪
        {ω | a ≤ |∑ ι : CubeDirection Λ M, (direction S ι r t).im * W ι.toLattice s ω|} := by
      intro ω hω
      change 2 * a < ‖H ω r t‖ at hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      obtain ⟨h1, h2⟩ := hnot
      have e1 : (H ω r t).re = ∑ ι : CubeDirection Λ M, (direction S ι r t).re * W ι.toLattice s ω := by
        rw [e, Complex.re_sum]
        exact sum_congr rfl fun ι _ => by rw [Complex.re_ofReal_mul, mul_comm]
      have e2 : (H ω r t).im = ∑ ι : CubeDirection Λ M, (direction S ι r t).im * W ι.toLattice s ω := by
        rw [e, Complex.im_sum]
        exact sum_congr rfl fun ι _ => by rw [Complex.im_ofReal_mul, mul_comm]
      have h3 := Complex.norm_le_abs_re_add_abs_im (H ω r t)
      rw [e1, e2] at h3
      have h4 := not_le.1 (show ¬ a ≤ _ from h1)
      have h5 := not_le.1 (show ¬ a ≤ _ from h2)
      linarith
    have hexp : -a ^ 2 / (2 * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = -R ^ 2 / (5832 * M) := by
      rw [NNReal.coe_inv, NNReal.coe_natCast, ha]
      field_simp
      ring
    have h1 := measure_abs_sum_le hW hs (fun ι => (direction S ι r t).re) hre ha0
    have h2 := measure_abs_sum_le hW hs (fun ι => (direction S ι r t).im) him ha0
    rw [hexp] at h1 h2
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [hp]
    linarith
  set U : Set Ω := ⋃ q ∈ (univ : Finset ((Λ × Fin M) × (Λ × Fin M))), {ω | 2 * a < ‖H ω q.1 q.2‖} with hU
  have hsub : {ω | ¬ matOpNorm (H ω) ≤ R} ⊆ U := by
    intro ω hω
    by_contra hnot
    refine hω ?_
    have hent : ∀ r t : Λ × Fin M, ‖H ω r t‖ ≤ 2 * a := by
      intro r t
      refine not_lt.1 fun h => hnot ?_
      exact Set.mem_biUnion (x := (r, t)) (mem_univ _) h
    have hrange : IsRangeOne (H ω) := QD.Lib.RangeOne.isRangeOne_sum_direction S _
    have hzero : ∀ r t : Λ × Fin M, ¬ supDist r.1.1 t.1.1 ≤ 1 → H ω r t = 0 := by
      intro r t h
      have hne : r.1 ≠ t.1 := by
        intro e
        refine h ?_
        rw [e, QD.Lib.Walk.supDist_self]
        exact zero_le_one
      have hnn : ¬ IsNNBond r.1.1 t.1.1 := by
        intro hb
        refine h (Finset.sup_le fun i _ => ?_)
        unfold IsNNBond at hb
        rw [← hb]
        exact single_le_sum (f := fun i => (r.1.1 i - t.1.1 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := congrFun (congrFun (hrange r.1 t.1 hne hnn) r.2) t.2
      exact this
    have hrow : ∀ r : Λ × Fin M, ∑ t, ‖H ω r t‖ ≤ R := by
      intro r
      have h1 : ∑ t, ‖H ω r t‖ = ∑ t ∈ univ.filter (fun t : Λ × Fin M => supDist r.1.1 t.1.1 ≤ 1), ‖H ω r t‖ := by
        refine (sum_filter_of_ne fun t _ h => ?_).symm
        by_contra hfar
        exact h (by rw [hzero r t hfar, norm_zero])
      rw [h1]
      refine (sum_le_card_nsmul _ _ (2 * a) fun t _ => hent r t).trans ?_
      rw [nsmul_eq_mul]
      have h2 : ((#(univ.filter fun t : Λ × Fin M => supDist r.1.1 t.1.1 ≤ 1) : ℕ) : ℝ) ≤ 27 * M := by
        exact_mod_cast card_near (M := M) r.1
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
      rw [ha]
      field_simp
      ring
    have hherm : (H ω).IsHermitian := QD.Lib.M6Path.isHermitian_input S _
    refine QD.Lib.Schur.norm_le_of_row_col_sum (H ω) hR hrow fun t => ?_
    refine le_of_eq_of_le (sum_congr rfl fun r _ => ?_) (hrow t)
    rw [← hherm.apply r t, norm_star]
  refine (measureReal_mono hsub (measure_ne_top P U)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ p fun q _ => hentry q.1 q.2).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hp]
  push_cast
  ring

end QD.M9Start
