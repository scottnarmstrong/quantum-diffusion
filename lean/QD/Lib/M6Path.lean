module

public import QD.Statements.M2.M2Continuation
public import QD.Lib.ExitTime
public import QD.Lib.NearUnique
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms

/-!
# Library: the stopped Brownian path of §10 and the differential (10.16) (§10.2 to §10.3)

The input is `H_s = hermitianBM S W s`, the input with the coordinates `W_ι(s)`. The solution of the paper is followed up to the
exit of `(s, W(s))` from a closed set of good inputs: those `(t, v)` for which the trace equation has a solution `g` near the
semicircle value, with its resolvent `G` and inverse Jacobian `J` bounded (`Setup.Base`) and the unknowns in a further closed set
`F` chosen by the user (the bounds that the user's argument reads up to the stopping time). The conditions are written with `G`
and `J` as unknowns, so that the set is closed; a solution of the conditions is the branch of the paper, and it is unique.

`Setup.exists_path`: the exit time (an `ℱ₊`-stopping time, `QD.Lib.ExitTime`) and the chosen solution `gs`.
`pair_ito`: along this path, Lemma 6.2 with `z₁ = z₂ = z`, `l₁ = false` and no input drift gives (10.16)
(`dX = ∑_ι N_ι dW_ι + ∑_𝒜 (X S_𝒜 X + Ψ_𝒜) ds` for `X = 𝒳(G, G)` or `X = 𝒳(G, G^*)`) and (10.30) (the continued
matrix). `input`, `isHermitian_input` and `continuous_siteTraces` are moved from the proof of `M6TraceClaim`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input with the coordinates `v` in the directions. -/
noncomputable def input (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι : CubeDirection Λ M, (v ι : ℂ) • direction S ι

lemma isHermitian_input (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) : (input S v).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [input, Matrix.sum_apply, Matrix.smul_apply, star_sum, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun ι _ => ?_
  congr 1
  exact (QD.Lib.Direction.isHermitian_direction S ι).apply i j

lemma continuous_siteTraces : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTraces Z := by
  refine continuous_pi fun x => ?_
  unfold siteTraces siteTrace
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_id.matrix_elem _ _)

/-- The coordinates of the Brownian family in the directions of the cube. -/
def coords {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : CubeDirection Λ M → ℝ :=
  fun ι => W ι.toLattice u ω

lemma hermitianBM_eq_input {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    hermitianBM S W u ω = input S (coords W u ω) :=
  rfl

lemma input_sub (S : Matrix Λ Λ ℝ) (v w : CubeDirection Λ M → ℝ) :
    input S v = input S w + ∑ ι : CubeDirection Λ M, ((v ι - w ι : ℝ) : ℂ) • direction S ι := by
  unfold input
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← add_smul]
  push_cast
  ring_nf

lemma continuous_input (S : Matrix Λ Λ ℝ) : Continuous fun v : CubeDirection Λ M → ℝ => input S v := by
  unfold input
  refine continuous_finsetSum _ fun ι _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const

/-- The fixed data of the closed set: the walk `S`, the parameter `z`, the semicircle value `m`, the final time `T`, the
closeness `ε`, the floor constant `c` and the norm constant `C`. -/
structure Setup (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) where
  S : Matrix Λ Λ ℝ
  z : ℂ
  m : ℂ
  T : ℝ
  ε : ℝ
  c : ℝ
  C : ℝ

/-- The length `h`, frozen after the time `T`. -/
noncomputable def Setup.len (D : Setup Λ M) (t : ℝ) : ℝ :=
  heightLength (1 - min t D.T) D.z.im

/-- The basic conditions on an input `H'` at time `t`, the trace field `g`, the resolvent `G` and the inverse Jacobian `J`. -/
structure Setup.Base (D : Setup Λ M) (t : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J : Matrix Λ Λ ℂ) : Prop where
  inv : shiftedArg H' D.S t D.z g * G = 1
  solves : ∀ x, g x = siteTrace G x
  upper : 0 < D.z.im → ∀ x, 0 ≤ (g x).im
  floor : ∀ x, D.c * (D.len t ^ 2)⁻¹ ≤ D.z.im + (1 - t) * (D.S *ᵥ fun y => (g y).im) x
  normG : ‖G‖ ≤ D.C * D.len t ^ 2
  close : ∀ x, ‖g x - D.m‖ ≤ D.ε
  invJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx D.S)) * J = 1
  normJ : ‖J‖ ≤ D.C

/-- The unknowns: the time, the coordinates, the trace field, the resolvent and the inverse Jacobian. -/
abbrev Unknowns (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  ℝ × (CubeDirection Λ M → ℝ) × (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ

/-- The inputs `(t, v)` for which the conditions have a solution whose unknowns lie in `F`. -/
def Setup.good (D : Setup Λ M) (F : Set (Unknowns Λ M)) : Set (ℝ × (CubeDirection Λ M → ℝ)) :=
  {p | p.1 ∈ Set.Icc 0 D.T ∧ ∃ g G J, D.Base p.1 (input D.S p.2) g G J ∧ (p.1, p.2, g, G, J) ∈ F}

lemma Setup.len_eq (D : Setup Λ M) {t : ℝ} (ht : t ≤ D.T) : D.len t = heightLength (1 - t) D.z.im := by
  unfold Setup.len
  rw [min_eq_left ht]

lemma Setup.continuous_len (D : Setup Λ M) (hT : 0 < 1 - D.T + D.z.im) : Continuous D.len := by
  unfold Setup.len heightLength
  refine Continuous.rpow_const (by fun_prop) fun t => Or.inl ?_
  have := min_le_right t D.T
  exact (show 0 < 1 - min t D.T + D.z.im by linarith).ne'

lemma Setup.len_pos (D : Setup Λ M) (hT : 0 < 1 - D.T + D.z.im) (t : ℝ) : 0 < D.len t := by
  refine Real.rpow_pos_of_pos ?_ _
  have := min_le_right t D.T
  linarith

/-- The set of good inputs is closed, if `F` is closed: the unknowns lie in a compact set. -/
lemma Setup.isClosed_good (D : Setup Λ M) (hT : 0 < 1 - D.T + D.z.im) (hC : 0 ≤ D.C) (B : ℝ) (hB : ∀ t, D.len t ≤ B)
    (hm : ∀ g : Λ → ℂ, (∀ x, ‖g x - D.m‖ ≤ D.ε) → ‖g‖ ≤ 2) (F : Set (Unknowns Λ M)) (hF : IsClosed F) :
    IsClosed (D.good F) := by
  set K : Set ((Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 (D.C * B ^ 2) ×ˢ Metric.closedBall 0 D.C with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set Z : Set ((ℝ × (CubeDirection Λ M → ℝ)) × K) :=
    {q | q.1.1 ∈ Set.Icc 0 D.T ∧ D.Base q.1.1 (input D.S q.1.2) q.2.1.1 q.2.1.2.1 q.2.1.2.2 ∧
      (q.1.1, q.1.2, q.2.1.1, q.2.1.2.1, q.2.1.2.2) ∈ F} with hZ
  have hlen0 := D.len_pos hT
  have hlen := D.continuous_len hT
  have himage : D.good F = Prod.fst '' Z := by
    ext p
    constructor
    · rintro ⟨hp, g, G, J, h, hF'⟩
      have h1 : ‖G‖ ≤ D.C * B ^ 2 :=
        h.normG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlen0 _).le (hB _) 2) hC)
      have h2 : (g, G, J) ∈ K := by
        refine ⟨?_, ?_, ?_⟩
        · exact mem_closedBall_zero_iff.2 (hm g h.close)
        · exact mem_closedBall_zero_iff.2 h1
        · exact mem_closedBall_zero_iff.2 h.normJ
      exact ⟨(p, ⟨(g, G, J), h2⟩), ⟨hp, h, hF'⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h, hF'⟩, rfl⟩
      exact ⟨hq, _, _, _, h, hF'⟩
  rw [himage]
  refine isClosedMap_fst_of_compactSpace _ ?_
  have ht : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.1.1 := by fun_prop
  have hv : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.1.2 := by fun_prop
  have hg : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.1 := by fun_prop
  have hG : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.2.1 := by fun_prop
  have hJ : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.2.2 := by fun_prop
  have hτ : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => (((1 - q.1.1 : ℝ)) : ℂ) := by fun_prop
  have hgx : ∀ x, Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.1 x :=
    fun x => (continuous_apply x).comp hg
  have hH : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => input D.S q.1.2 :=
    (continuous_input D.S).comp hv
  have hA : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K =>
      shiftedArg (input D.S q.1.2) D.S q.1.1 D.z q.2.1.1 := by
    unfold shiftedArg orbDiag
    refine (hH.sub continuous_const).sub (hτ.smul (Continuous.matrix_diagonal (continuous_pi fun a => ?_)))
    exact (continuous_apply a.1).comp (continuous_const.matrix_mulVec hg)
  have htwo : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => twoRes q.2.1.2.1 q.2.1.2.1 := by
    refine continuous_matrix fun x y => ?_
    unfold twoRes
    refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
    exact (hG.matrix_elem _ _).mul (hG.matrix_elem _ _)
  have hl : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => D.len q.1.1 := hlen.comp ht
  have key : Z = {q | q.1.1 ∈ Set.Icc 0 D.T} ∩
      ({q | shiftedArg (input D.S q.1.2) D.S q.1.1 D.z q.2.1.1 * q.2.1.2.1 = 1} ∩
      ((⋂ x, {q | q.2.1.1 x = siteTrace q.2.1.2.1 x}) ∩
      ((⋂ (_ : 0 < D.z.im), ⋂ x, {q | 0 ≤ (q.2.1.1 x).im}) ∩
      ((⋂ x, {q | D.c * (D.len q.1.1 ^ 2)⁻¹ ≤ D.z.im + (1 - q.1.1) * (D.S *ᵥ fun y => (q.2.1.1 y).im) x}) ∩
      ({q | ‖q.2.1.2.1‖ ≤ D.C * D.len q.1.1 ^ 2} ∩
      ((⋂ x, {q | ‖q.2.1.1 x - D.m‖ ≤ D.ε}) ∩
      ({q | (1 - ((1 - q.1.1 : ℝ) : ℂ) • (twoRes q.2.1.2.1 q.2.1.2.1 * cplx D.S)) * q.2.1.2.2 = 1} ∩
      ({q | ‖q.2.1.2.2‖ ≤ D.C} ∩
      {q | (q.1.1, q.1.2, q.2.1.1, q.2.1.2.1, q.2.1.2.2) ∈ F})))))))) := by
    ext q
    simp only [hZ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h0, h, hF'⟩
      exact ⟨h0, h.inv, h.solves, h.upper, h.floor, h.normG, h.close, h.invJ, h.normJ, hF'⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
  rw [key]
  refine (isClosed_Icc.preimage ht).inter ?_
  refine (isClosed_eq (hA.matrix_mul hG) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_eq (hgx x)
    ((continuous_apply x).comp (continuous_siteTraces.comp hG))).inter ?_
  refine (isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_le continuous_const (Complex.continuous_im.comp (hgx x))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le ?_ ?_).inter ?_
  · exact continuous_const.mul ((hl.pow 2).inv₀ fun q => pow_ne_zero 2 (hlen0 _).ne')
  · have h1 : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => (D.S *ᵥ fun y => (q.2.1.1 y).im) x :=
      (continuous_apply x).comp (continuous_const.matrix_mulVec
        (continuous_pi fun y => Complex.continuous_im.comp (hgx y)))
    exact continuous_const.add ((continuous_const.sub ht).mul h1)
  refine (isClosed_le hG.norm (continuous_const.mul (hl.pow 2))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le ((hgx x).sub continuous_const).norm continuous_const).inter ?_
  refine (isClosed_eq ((continuous_const.sub (hτ.smul (htwo.matrix_mul continuous_const))).matrix_mul hJ)
    continuous_const).inter ?_
  refine (isClosed_le hJ.norm continuous_const).inter ?_
  exact hF.preimage (ht.prodMk (hv.prodMk (hg.prodMk (hG.prodMk hJ))))

/-- A solution of the conditions is the upper solution, respectively the positive branch, and `G`, `J` are the resolvent and
the inverse Jacobian. -/
lemma Setup.Base.spec (D : Setup Λ M) {t : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J : Matrix Λ Λ ℂ} (h : D.Base t H' g G J) (him : 0 ≤ D.z.im)
    (hc : 0 < D.c) (hlen : 0 < D.len t) (ht : t ≤ 1) (ht1 : D.z.im = 0 → t < 1) :
    G = shiftedResolvent H' D.S t D.z g ∧ J = traceSolve D.S t G ∧ SolvesShifted H' D.S t D.z g ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx D.S)) ∧
      (if 0 < D.z.im then IsUpperSolution H' D.S t D.z g else IsPositiveBranch H' D.S t D.z.re g) := by
  have hG : G = shiftedResolvent H' D.S t D.z g := (Matrix.inv_eq_right_inv h.inv).symm
  have hJ : J = traceSolve D.S t G := (Matrix.inv_eq_right_inv h.invJ).symm
  have hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx D.S)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h.invJ)
  have hsol : SolvesShifted H' D.S t D.z g :=
    ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h.inv), fun x => hG ▸ h.solves x⟩
  refine ⟨hG, hJ, hsol, hU, ?_⟩
  split_ifs with hη
  · exact ⟨hη, hsol, h.upper hη⟩
  · have h0 : D.z.im = 0 := le_antisymm (not_lt.1 hη) him
    have hz : D.z = (D.z.re : ℂ) := Complex.ext rfl h0
    have htl := ht1 h0
    refine ⟨htl, hz ▸ hsol, fun x => ?_, ?_⟩
    · have h1 := h.floor x
      rw [h0, zero_add] at h1
      have h2 : 0 < D.c * (D.len t ^ 2)⁻¹ := mul_pos hc (inv_pos.2 (pow_pos hlen 2))
      exact pos_of_mul_pos_right (h2.trans_le h1) (sub_nonneg.2 ht)
    · rw [← hz, ← hG]
      exact hU

/-- Two solutions of the conditions at the same time and input have the same trace field, if the closeness `ε` is small. -/
lemma Setup.Base.unique (D : Setup Λ M) (hM : 0 < M) (hSnorm : ‖cplx D.S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ D.S x y)
    (hS1 : ∀ x, ∑ y, D.S x y = 1) (him : 0 ≤ D.z.im) (hc : 0 < D.c) (hε : 0 ≤ D.ε)
    (hsmall : 4 * D.C ^ 2 / D.c * D.ε < 1) (hm : ∀ g : Λ → ℂ, (∀ x, ‖g x - D.m‖ ≤ D.ε) → ‖g‖ ≤ 2)
    {t : ℝ} (ht : t ≤ 1) (ht1 : D.z.im = 0 → t < 1) (hlen : D.len t ^ 2 = (1 - t + D.z.im)⁻¹)
    (hbase : 0 < 1 - t + D.z.im) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : H'.IsHermitian) {g g' : Λ → ℂ}
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J J' : Matrix Λ Λ ℂ} (h : D.Base t H' g G J)
    (h' : D.Base t H' g' G' J') : g = g' := by
  have hlen2 : 0 < D.len t ^ 2 := by
    rw [hlen]
    exact inv_pos.2 hbase
  have hlen0 : 0 < D.len t := by
    refine Real.rpow_pos_of_pos ?_ _
    rcases min_cases t D.T with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [h1]
      exact hbase
    · rw [h1]
      linarith
  obtain ⟨hG, hJ, hsol, hU, -⟩ := h.spec D him hc hlen0 ht ht1
  obtain ⟨-, -, hsol', -, -⟩ := h'.spec D him hc hlen0 ht ht1
  have h2 : ∀ (f : Λ → ℂ), (∀ x, ‖f x - D.m‖ ≤ D.ε) → ∀ x, ‖f x‖ ≤ 2 := fun f hf x =>
    (norm_le_pi_norm f x).trans (hm f hf)
  refine QD.Lib.NearUnique.eq_of_solves hM D.S hSnorm hS0 hS1 H' hH' t D.z g g' hsol hsol' (D.c * (D.len t ^ 2)⁻¹)
    (D.C * D.len t ^ 2) D.C (2 * D.ε) (mul_pos hc (inv_pos.2 hlen2)) h.floor h'.floor (hG ▸ h.normG) (hG ▸ hU)
    (hG ▸ hJ ▸ h.normJ) (h2 g h.close) (h2 g' h'.close) (fun x => ?_) (mul_nonneg zero_le_two hε) ?_
  · have := norm_sub_le_norm_sub_add_norm_sub (g x) D.m (g' x)
    have h3 := h'.close x
    rw [norm_sub_rev] at h3
    linarith [h.close x]
  · have hτ : 0 ≤ 1 - t := sub_nonneg.2 ht
    have h3 : (1 - t) * D.len t ^ 2 ≤ 1 := by
      rw [hlen, ← div_eq_mul_inv, div_le_one hbase]
      linarith
    have h4 : 0 ≤ (1 - t) * D.len t ^ 2 := mul_nonneg hτ hlen2.le
    have e : D.C * ((1 - t) ^ 2 * (D.C * D.len t ^ 2) * (2 / (D.c * (D.len t ^ 2)⁻¹)) * (2 * D.ε)) =
        4 * D.C ^ 2 / D.c * D.ε * ((1 - t) * D.len t ^ 2) ^ 2 := by
      have := hlen0.ne'
      field_simp
      ring
    rw [e]
    refine lt_of_le_of_lt (mul_le_of_le_one_right ?_ (pow_le_one₀ h4 h3)) hsmall
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hc.le) hε

/-- The stopped path: the exit time `σ` of `(s, W(s))` from the good inputs before `T` (an `ℱ₊`-stopping time, not before any
`s ≤ T` up to which the path is good), the chosen solution `gs` (a solution with unknowns in `F` wherever there is one), and
almost surely continuous paths started at zero, which are good up to `σ`. -/
theorem Setup.exists_path (D : Setup Λ M) (F : Set (Unknowns Λ M)) (hclosed : IsClosed (D.good F))
    (hstart : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good F) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) :
    ∃ (σ : Ω → ℝ≥0) (gs : ℝ≥0 → Ω → Λ → ℂ),
      IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0)) ∧
      (∀ ω (s : ℝ≥0), (s : ℝ) ≤ D.T → (∀ u ≤ s, ((u : ℝ), coords W u ω) ∈ D.good F) → s ≤ σ ω) ∧
      (∀ (u : ℝ≥0) (ω : Ω), ((u : ℝ), coords W u ω) ∈ D.good F → ∃ G J, D.Base u (hermitianBM D.S W u ω) (gs u ω) G J ∧
        ((u : ℝ), coords W u ω, gs u ω, G, J) ∈ F) ∧
      ∀ᵐ ω ∂P, (∀ ι : CubeDirection Λ M, Continuous fun u => W ι.toLattice u ω) ∧
        (∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0) ∧ ∀ u ≤ σ ω, ((u : ℝ), coords W u ω) ∈ D.good F := by
  have hT0 : 0 ≤ D.T := hstart.1.2
  set Y : ℝ≥0 → Ω → ℝ × (CubeDirection Λ M → ℝ) := fun u ω => ((u : ℝ), coords W u ω) with hY
  have hYm : ∀ u, Measurable[ℱ u] (Y u) := fun u =>
    measurable_const.prodMk (@Measurable.of_eval _ _ _ (ℱ u) _ _ fun ι => hW.2.2.2.1 ι.toLattice u)
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := QD.Lib.ExitTime.exists_exit ℱ Y hYm (D.good F) hclosed D.T.toNNReal
  classical
  set gs : ℝ≥0 → Ω → Λ → ℂ := fun (u : ℝ≥0) (ω : Ω) =>
    if hex : ∃ g G J, D.Base u (input D.S (coords W u ω)) g G J ∧ ((u : ℝ), coords W u ω, g, G, J) ∈ F then hex.choose
    else 0 with hgs
  have hgsC : ∀ (u : ℝ≥0) (ω : Ω), ((u : ℝ), coords W u ω) ∈ D.good F → ∃ G J, D.Base u (hermitianBM D.S W u ω) (gs u ω) G J ∧
      ((u : ℝ), coords W u ω, gs u ω, G, J) ∈ F := by
    intro u ω hu
    obtain ⟨-, hex⟩ := hu
    have e : gs u ω = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  refine ⟨σ, gs, hσ, fun ω s hs h => hσ1 ω s ?_ h, hgsC, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hT0]
    exact hs
  · have h1 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun u => W ι.toLattice u ω :=
      ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
    have h2 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0 :=
      ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h1, h2] with ω h3 h4
    refine ⟨h3, h4, hσ2 ω (NNReal.continuous_coe.prodMk (continuous_pi h3)) ?_⟩
    have e : Y 0 ω = (0, 0) := Prod.ext NNReal.coe_zero (funext h4)
    rw [e]
    exact hstart

/-- On the good set the branch condition and the invertible Jacobian of Lemma 6.1 hold. -/
lemma Setup.branch_of_base (D : Setup Λ M) (hT : 0 < 1 - D.T + D.z.im) (hT1 : D.T ≤ 1) (hTη : D.z.im = 0 → D.T < 1)
    (him : 0 ≤ D.z.im) (hc : 0 < D.c) {t : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J : Matrix Λ Λ ℂ} (htT : t ≤ D.T) (h : D.Base t H' g G J) :
    (if 0 < D.z.im then IsUpperSolution H' D.S t D.z g else IsPositiveBranch H' D.S t D.z.re g) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g) *
        cplx D.S)) := by
  obtain ⟨hG, -, -, hU, hbr⟩ := h.spec D him hc (D.len_pos hT t) (htT.trans hT1) fun h0 => lt_of_le_of_lt htT (hTη h0)
  exact ⟨hbr, hG ▸ hU⟩

lemma inputDrift_zero_right (S : Matrix Λ Λ ℝ) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes (inputDrift S s A 0) B + twoRes A (inputDrift S s B 0) = 0 := by
  have e : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
    funext x
    simp [siteTraces, siteTrace]
  have h2 : orbDiag (M := M) (0 : Λ → ℂ) = 0 := by
    simp [orbDiag]
  have h0 : ∀ C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, inputDrift S s C 0 = 0 := fun C => by
    have h1 : inputTraceDrift S s C 0 = 0 := by
      simp [inputTraceDrift, e]
    rw [inputDrift, h1, Matrix.mulVec_zero, h2]
    simp
  rw [h0, h0]
  funext x y
  simp [twoRes]

/-- **(10.16) and (10.30)** (§10.3, proof of Lemma 10.7): along `H_s = hermitianBM S W s`, up to a stopping time `σ`
and a final time `s_T ≤ 1`, with the branch condition almost surely, `X = 𝒳(G, G₂)` with `G₂ = G` (`l = false`) or `G₂ = G^*`
(`l = true`) satisfies `dX = ∑_ι N_ι dW_ι + ∑_𝒜 (X S_𝒜 X + Ψ_𝒜) ds`, and the continued matrix `𝒴 = 𝓡X` to a horizon `s'` satisfies
`d𝒴 = ∑_ι 𝓡N_ι𝓡' dW_ι + ∑_𝒜 𝓡(Ψ_𝒜 + (s'-s)∑_{ι∈𝒜} N_ιS𝓡N_ι)𝓡' ds` (Lemma 6.2 with no input drift). -/
theorem pair_ito (hCont : QD.M2Continuation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ) (hzre : z.re ∈ Set.Icc a b')
    (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (l : Bool) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (sT : ℝ≥0)
    (hsT : (sT : ℝ) ≤ 1) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime ℱ σ) (gs : ℝ≥0 → Ω → Λ → ℂ)
    (hbranch : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ σ ω) →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) •
        (twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω))
          (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)) *
          cplx (walkMatrix cd Λ)))) :
    let S := walkMatrix cd Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let Gv : (ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → Bool → (ℝ≥0 → Ω → Λ → ℂ) → ℝ≥0 → Ω →
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun Hh l g t ω =>
      if l then shiftedResolvent (Hh t ω) S t (conj z) (fun x => conj (g t ω x)) else shiftedResolvent (Hh t ω) S t z (g t ω)
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM S W t ω
    let G₁ := Gv H false gs
    let G₂ := Gv H l gs
    let live : ℝ≥0 → Ω → Prop := fun t ω => 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ σ ω
    let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G₁ t ω) (G₂ t ω)
    let Nι : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι s ω => pairNoise S s (G₁ s ω) (G₂ s ω) ι
    let Ψ : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun r s ω => pairRootDrift S s (G₁ s ω) (G₂ s ω) r
    let Xdrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => ∑ r : Root Λ, (X s ω * cplx (rootMatrix S r) * X s ω + Ψ r s ω)
    ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁₀ g₂₀ : ℝ≥0 → Ω → Λ → ℂ),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧ IsStronglyProgressive ℱ g₁₀ ∧
      IsStronglyProgressive ℱ g₂₀ ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ g₁₀ t ω = gs t ω ∧ g₂₀ t ω = gs t ω) ∧
    let G₁₀ := Gv H₀ false g₁₀
    let G₂₀ := Gv H₀ l g₂₀
    let X₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G₁₀ t ω) (G₂₀ t ω)
    let Nι₀ : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι s ω => pairNoise S s (G₁₀ s ω) (G₂₀ s ω) ι
    (∃ NX : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => Nι₀ ι s ω') ω) NX ∧
      ∀ᵐ ω ∂P, ∀ t, live t ω →
        IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Xdrift s.toNNReal ω)) volume ((0 : ℝ≥0) : ℝ) t ∧
        X t ω = X 0 ω + (NX t ω - NX 0 ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Xdrift s ω)) 0 t)) ∧
    ∀ s' : ℝ≥0, sT ≤ s' → (s' : ℝ) ≤ 1 →
      (∀ᵐ ω ∂P, ∀ t, live t ω → IsUnit (1 - ((s' - t : ℝ) : ℂ) • (X t ω * cplx S))) →
      let R : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X s ω)
      let R' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X s ω)
      let Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => continuation S (s' - s) (X s ω)
      let R₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X₀ s ω)
      let R₀' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X₀ s ω)
      let Ydrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω =>
        ∑ r : Root Λ, R s ω * (Ψ r s ω + ((s' - s : ℝ) : ℂ) •
            ∑ ι : CubeDirection Λ M with ι.root = r, Nι ι s ω * cplx S * R s ω * Nι ι s ω) * R' s ω
      ∃ NY : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        IsItoIntegral P ℱ Wc
          (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => R₀ s ω' * Nι₀ ι s ω' * R₀' s ω') ω) NY ∧
        ∀ᵐ ω ∂P, ∀ t, live t ω →
          IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Ydrift s.toNNReal ω)) volume ((0 : ℝ≥0) : ℝ) t ∧
          Y t ω = Y 0 ω + (NY t ω - NY 0 ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Ydrift s ω)) 0 t) := by
  intro S Wc Gv H G₁ G₂ live X Nι Ψ Xdrift
  have hHm : Measurable[ℱ 0] (H 0) :=
    (continuous_input S).measurable.comp (@Measurable.of_eval _ _ _ (ℱ 0) _ _ fun ι => hW.2.2.2.1 ι.toLattice 0)
  have hdriftint : ∀ t : ℝ≥0, Matrix.of (timeIntegral (fun _ => Matrix.of.symm
      (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t) = 0 := by
    intro t
    have e : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t = 0 :=
      intervalIntegral.integral_zero
    rw [e]
    rfl
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → t ≤ sT → H t ω = H 0 ω +
      ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι 0 ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t) :=
    ae_of_all _ fun ω t _ _ => by
      rw [hdriftint, add_zero]
      exact input_sub S _ _
  have hbr2 : ∀ᵐ ω ∂P, ∀ t, live t ω → ∀ zg ∈ [(z, gs), (z, gs)],
      (if 0 < zg.1.im then IsUpperSolution (H t ω) S t zg.1 (zg.2 t ω)
        else IsPositiveBranch (H t ω) S t zg.1.re (zg.2 t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t zg.1 (zg.2 t ω))
        (shiftedResolvent (H t ω) S t zg.1 (zg.2 t ω)) * cplx S)) := by
    filter_upwards [hbranch] with ω hω t ht zg hzg
    have e : zg = (z, gs) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzg
      exact hzg
    rw [e]
    exact hω t ht
  obtain ⟨H₀, g₁₀, g₂₀, hp1, hp2, hp3, hag, ⟨NX, hNX, hdecX⟩, hcontd⟩ := hCont cstar hcs hcs' a b' ha hab hb' n Λ hΛ
    cd hcd hdeg M hM z z false l hzre hzre hη0 hη1 rfl Ω mΩ P ℱ W hW 0 sT σ zero_le hsT hσ H (fun _ _ => 0) gs gs hHm
    (ae_of_all _ fun ω => isHermitian_input S _) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbr2
  simp only [inputDrift_zero_right, add_zero] at hdecX
  refine ⟨H₀, g₁₀, g₂₀, hp1, hp2, hp3, hag, ⟨NX, hNX, hdecX⟩, fun s' hs' hs'1 hU => ?_⟩
  obtain ⟨NY, hNY, hdecY⟩ := hcontd s' hs' hs'1 hU
  simp only [inputDrift_zero_right, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hdecY
  exact ⟨NY, hNY, hdecY⟩

end QD.Lib.M6Path
