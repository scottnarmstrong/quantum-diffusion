module

public import QD.Lib.LatticeSelfAdjoint
public import QD.Lib.LatticeNoise
public import QD.Lib.DiagonalResolvent
public import QD.Lib.MeasurableFrame
public import QD.Lib.Walk
public import UnboundedSpectral.Proofs.SelfAdjointResolvent
public import UnboundedSpectral.Proofs.EssSelfAdjointCriterion
public import UnboundedSpectral.Proofs.SymmetricClosure
public import UnboundedSpectral.Proofs.BorelCalculusExists
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Library: the lattice resolvent as a measurable function of the matrix, and the mixture form of assumption (H)

proof of Proposition 3.4 ("Integrating the conditional statements over the law of `c`"): a statement about an arbitrary
probability space carrying `(c, H)` needs the quantities of the resolvent to be measurable functions of the matrix `H`; the paper
leaves this implicit. On the measurable set `Good` of Hermitian matrices with nearest-neighbour blocks and logarithmically growing
entries, where `H` is essentially self-adjoint (proof of Proposition 15.1), the resolvents of the truncations of `H` to boxes
converge to the
resolvent of `H`. The law of `H` is the mixture over the law of `c` of the images of independent standard Gaussians.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate NNReal ENNReal

namespace QD.Lib.ResolventLimit

open QD.Lib.LatticeSelfAdjoint

variable {M : ℕ}

/-- The matrices on which the operator is essentially self-adjoint by the argument of Proposition 15.1: Hermitian,
nearest-neighbour
blocks, and entries of logarithmic growth. -/
structure Good (h : Mat M) : Prop where
  herm : ∀ a b, h b a = conj (h a b)
  star : ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → h a b = 0
  growth : ∃ n : ℕ, ∀ a b : Site × Fin M, ‖h a b‖ ≤ n * √(Real.log (2 + max 1 (supDist a.1 0 : ℝ)))

lemma measurableSet_good : MeasurableSet {h : Mat M | Good h} := by
  have hent : ∀ a b : Site × Fin M, Measurable fun h : Mat M => h a b :=
    QD.Lib.MeasurableFrame.measurable_entry measurable_id
  have e : {h : Mat M | Good h} =
      (⋂ a, ⋂ b, {h : Mat M | h b a = conj (h a b)}) ∩
      (⋂ a : Site × Fin M, ⋂ b : Site × Fin M, ⋂ _ : a.1 ∉ QD.Lib.LatticeSupport.starSites b.1, {h : Mat M | h a b = 0}) ∩
      ⋃ n : ℕ, ⋂ a : Site × Fin M, ⋂ b : Site × Fin M,
        {h : Mat M | ‖h a b‖ ≤ n * √(Real.log (2 + max 1 (supDist a.1 0 : ℝ)))} := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun g => ⟨⟨g.herm, g.star⟩, g.growth⟩, fun g => ⟨g.1.1, g.1.2, g.2⟩⟩
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_eq_fun (hent b a) (Complex.continuous_conj.measurable.comp (hent a b))
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hent a b) measurable_const
  · exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_le (hent a b).norm measurable_const

lemma mem_near_of_mem_starSites {x y : Site} (h : x ∈ QD.Lib.LatticeSupport.starSites y) : y ∈ near x := by
  refine mem_near.2 fun i => ?_
  have hc : ∀ j : Fin 3, 0 ≤ coordVec j i ∧ coordVec j i ≤ 1 := by
    intro j
    rw [coordVec, Pi.single_apply]
    split_ifs <;> omega
  simp only [QD.Lib.LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at h
  rcases h with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · omega
  · have := hc j
    simp only [Pi.add_apply]
    omega
  · have := hc j
    simp only [Pi.sub_apply]
    omega

lemma Good.near_zero {h : Mat M} (g : Good h) (a b : Site × Fin M) (hab : b.1 ∉ near a.1) : h a b = 0 :=
  g.star a b fun k => hab (mem_near_of_mem_starSites k)

lemma Good.essentiallySelfAdjoint {h : Mat M} (g : Good h) : IsEssentiallySelfAdjoint (hamOp h) := by
  obtain ⟨n, hn⟩ := g.growth
  refine isEssentiallySelfAdjoint_hamOp g.herm g.near_zero
    (EssSelfAdjointCriterion.proof SymmetricClosure.proof) n fun R hR a b hab => (hn a b).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)) (Nat.cast_nonneg _)
  · exact add_pos_of_pos_of_nonneg two_pos (zero_le_one.trans (le_max_left _ _))
  · exact add_le_add le_rfl (max_le hR hab)

lemma Good.finite_column {h : Mat M} (g : Good h) (b : Site × Fin M) : (Function.support fun a => h a b).Finite := by
  refine (nbhd b).finite_toSet.subset fun a ha => ?_
  by_contra k
  exact ha (g.near_zero a b fun m => k (mem_nbhd_comm.1 (mem_nbhd.2 m)))

lemma Good.exists_calculus {h : Mat M} (g : Good h) :
    ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ :=
  UnboundedSpectral.BorelCalculusExists.proof (Hil M) _ g.essentiallySelfAdjoint

/-- The truncation of `h` to the orbitals of the box of radius `k`. -/
noncomputable def trunc (h : Mat M) (k : ℕ) : Matrix (ball M k) (ball M k) ℂ :=
  Matrix.of fun a b => h a.1 b.1

open Classical in
/-- The entry `(a, b)` of the resolvent of the truncation, on the good matrices. -/
noncomputable def truncRes (z : ℂ) (a b : Site × Fin M) (k : ℕ) (h : Mat M) : ℂ :=
  if hk : Good h ∧ a ∈ ball M k ∧ b ∈ ball M k then
    (trunc h k - z • (1 : Matrix (ball M k) (ball M k) ℂ))⁻¹ ⟨a, hk.2.1⟩ ⟨b, hk.2.2⟩
  else 0

/-- The entry `(a, b)` of the resolvent `(h - z)⁻¹`, as a function of the matrix alone. -/
noncomputable def res (z : ℂ) (a b : Site × Fin M) (h : Mat M) : ℂ :=
  limUnder atTop fun k => truncRes z a b k h

lemma measurable_truncRes (z : ℂ) (a b : Site × Fin M) (k : ℕ) : Measurable (truncRes z a b k) := by
  classical
  by_cases hk : a ∈ ball M k ∧ b ∈ ball M k
  · have hF : Measurable fun h : Mat M => trunc h k - z • (1 : Matrix (ball M k) (ball M k) ℂ) :=
      QD.Lib.MeasurableFrame.measurable_matrix fun i j =>
        (QD.Lib.MeasurableFrame.measurable_entry measurable_id i.1 j.1).sub_const _
    have e : truncRes z a b k = fun h => if h ∈ {h : Mat M | Good h} then
        (trunc h k - z • (1 : Matrix (ball M k) (ball M k) ℂ))⁻¹ ⟨a, hk.1⟩ ⟨b, hk.2⟩ else 0 := by
      funext h
      by_cases hg : Good h
      · rw [truncRes, dite_eq_left ⟨hg, hk⟩, ite_eq_left (show h ∈ {h : Mat M | Good h} from hg)]
      · rw [truncRes, dite_eq_right (fun c => hg c.1), ite_eq_right (show h ∉ {h : Mat M | Good h} from hg)]
    rw [e]
    exact Measurable.ite measurableSet_good
      (QD.Lib.MeasurableFrame.measurable_entry (QD.Lib.MeasurableFrame.measurable_inv hF) _ _) measurable_const
  · have e : truncRes z a b k = fun _ => 0 := funext fun h => dite_eq_right fun c => hk c.2
    rw [e]
    exact measurable_const

/-- The resolvent of a finite Hermitian matrix at a non-real point. -/
lemma hermitian_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) : IsUnit (T - z • (1 : Matrix ι ι ℂ)) ∧ ∀ w : ι → ℂ, ∀ i : ι,
      ‖((T - z • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ w) i‖ ≤ |z.im|⁻¹ * ‖WithLp.toLp 2 w‖ := by
  have key : ∀ y : ι → ℂ, |z.im| * ‖WithLp.toLp 2 y‖ ≤
      ‖WithLp.toLp 2 ((T - z • (1 : Matrix ι ι ℂ)) *ᵥ y)‖ := by
    intro y
    set Y : EuclideanSpace ℂ ι := WithLp.toLp 2 y with hY
    have e : WithLp.toLp 2 ((T - z • (1 : Matrix ι ι ℂ)) *ᵥ y) = Matrix.toEuclideanLin T Y - z • Y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_sub, WithLp.toLp_smul]
      rfl
    have hre : (⟪Y, Matrix.toEuclideanLin T Y⟫_ℂ).im = 0 :=
      (Matrix.isSymmetric_toEuclideanLin_iff.2 hT).im_inner_self_apply Y
    have him : (⟪Y, Matrix.toEuclideanLin T Y - z • Y⟫_ℂ).im = -(z.im * ‖Y‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hre, zero_sub]
      change -(z * ((‖Y‖ : ℝ) : ℂ) ^ 2).im = -(z.im * ‖Y‖ ^ 2)
      rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
    have h1 : |z.im| * ‖Y‖ ^ 2 ≤ ‖Y‖ * ‖Matrix.toEuclideanLin T Y - z • Y‖ := by
      have h := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) Y (Matrix.toEuclideanLin T Y - z • Y))
      rwa [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖Y‖)] at h
    rw [e]
    rcases (norm_nonneg Y).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    exact le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) h1) h0
  have hunit : IsUnit (T - z • (1 : Matrix ι ι ℂ)) := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun u v huv => ?_
    have h := key (u - v)
    rw [Matrix.mulVec_sub, sub_eq_zero.2 huv, WithLp.toLp_zero, norm_zero] at h
    have h0 : ‖WithLp.toLp 2 (u - v)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h (abs_pos.2 hz)) (norm_nonneg _)
    rw [norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at h0
    exact h0
  refine ⟨hunit, fun w i => ?_⟩
  set y : ι → ℂ := (T - z • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ w with hy
  have hw : (T - z • (1 : Matrix ι ι ℂ)) *ᵥ y = w := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      Matrix.one_mulVec]
  have h := key y
  rw [hw] at h
  refine le_trans (PiLp.norm_apply_le (WithLp.toLp 2 y) i) ?_
  rwa [le_inv_mul_iff₀ (abs_pos.2 hz)]

/-- The range of `h - z` on the finitely supported vectors is dense. -/
lemma exists_approx {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    {z : ℂ} (hz : z.im ≠ 0) (w : Hil M) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (hamOp h).domain, ‖(hamOp h φ - z • (φ : Hil M)) - w‖ < ε := by
  have hres := (QD.Lib.DiagonalResolvent.calculus_resolvent SelfAdjointResolvent.proof hΦ hz).1
  obtain ⟨hmem, happ⟩ := hres.1 w
  set φ₀ : Hil M := Φ (fun s => ((s : ℂ) - z)⁻¹) w with hφ₀
  set v : Hil M := (hamOp h).closure ⟨φ₀, hmem⟩ with hv
  by_cases hc : (hamOp h).IsClosable
  · have hg : (φ₀, v) ∈ closure ((hamOp h).graph : Set (Hil M × Hil M)) := by
      have h1 := (hamOp h).closure.mem_graph ⟨φ₀, hmem⟩
      rw [← hc.graph_closure_eq_closure_graph] at h1
      exact h1
    have hd : 0 < ε / (1 + ‖z‖) := div_pos hε (by positivity)
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 hg _ hd
    obtain ⟨φ, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hq
    refine ⟨φ, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
    have e : (hamOp h φ - z • (φ : Hil M)) - w = -(v - q.2) + z • (φ₀ - q.1) := by
      rw [← happ, ← h1, ← h2, smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg, norm_smul]
    refine (add_lt_add_of_lt_of_le hdist.2 (mul_le_mul_of_nonneg_left hdist.1.le (norm_nonneg z))).trans_eq ?_
    field_simp
  · have hcl : (hamOp h).closure = hamOp h := by
      rw [LinearPMap.closure_def' hc]
    have hmem' : φ₀ ∈ (hamOp h).domain := hcl ▸ hmem
    refine ⟨⟨φ₀, hmem'⟩, ?_⟩
    have e : hamOp h ⟨φ₀, hmem'⟩ = v := (hamOp h).le_closure.2 rfl
    rw [e, happ, sub_self, norm_zero]
    exact hε

/-- **Strong resolvent convergence of the truncations**, entry by entry. -/
lemma tendsto_truncRes {h : Mat M} (g : Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (a b : Site × Fin M) :
    Tendsto (fun k => truncRes z a b k h) atTop
      (𝓝 ⟪basisVec a.1 a.2, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec b.1 b.2)⟫_ℂ) := by
  classical
  set R : Hil M →L[ℂ] Hil M := Φ fun s => ((s : ℂ) - z)⁻¹ with hR
  obtain ⟨hres, hnorm, -, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent SelfAdjointResolvent.proof hΦ hz
  have hzi : 0 < |z.im| := abs_pos.2 hz
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨φ, hφ⟩ := exists_approx hΦ hz (basisVec b.1 b.2) (show 0 < ε * |z.im| / 3 by positivity)
  set ψ : Hil M := hamOp h φ - z • (φ : Hil M) with hψ
  have hfin : (Function.support ((φ : Hil M) : Site × Fin M → ℂ)).Finite := φ.2
  set F := hfin.toFinset with hF
  have hF0 : ∀ c, c ∉ F → (φ : Hil M) c = 0 := fun c hc => by
    by_contra k
    exact hc (hfin.mem_toFinset.2 k)
  set G : Finset (Site × Fin M) := F ∪ F.biUnion nbhd ∪ {a, b} with hG
  set N : ℕ := G.sup fun p => supDist p.1 0 with hN
  refine ⟨N, fun k hk => ?_⟩
  have hGk : ∀ p ∈ G, p ∈ ball M k := fun p hp =>
    mem_ball.2 ((Finset.le_sup (f := fun p : Site × Fin M => supDist p.1 0) hp).trans hk)
  have hFk : F ⊆ ball M k := fun p hp => hGk p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have ha : a ∈ ball M k := hGk a (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hb : b ∈ ball M k := hGk b (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have hψa : ∀ c, ψ c = (∑ d ∈ F, h c d * (φ : Hil M) d) - z * (φ : Hil M) c := by
    intro c
    rw [hψ, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hamOp_apply g.near_zero φ F hF0]
  have hψ0 : ∀ c, c ∉ ball M k → ψ c = 0 := by
    intro c hc
    rw [hψa, hF0 c fun m => hc (hFk m), mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [g.near_zero c d fun m => ?_, zero_mul]
    refine hc (hGk c (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩))))
    exact mem_nbhd_comm.1 (mem_nbhd.2 m)
  set T := trunc h k - z • (1 : Matrix (ball M k) (ball M k) ℂ) with hT
  have hherm : (trunc h k).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change conj (h j.1 i.1) = h i.1 j.1
    rw [g.herm i.1 j.1, Complex.conj_conj]
  obtain ⟨hunit, hbound⟩ := hermitian_resolvent hherm hz
  set u : ball M k → ℂ := fun i => (φ : Hil M) i.1 with hu
  set v : ball M k → ℂ := fun i => ψ i.1 with hv
  have hTu : T *ᵥ u = v := by
    funext i
    rw [hT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change _ = ψ i.1
    rw [hψa]
    congr 1
    change (∑ j : ball M k, h i.1 j.1 * (φ : Hil M) j.1) = _
    rw [Finset.sum_coe_sort (ball M k) fun d => h i.1 d * (φ : Hil M) d]
    exact (Finset.sum_subset hFk fun d _ hd => by rw [hF0 d hd, mul_zero]).symm
  have hinv : T⁻¹ *ᵥ v = u := by
    rw [← hTu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      Matrix.one_mulVec]
  set δ : ball M k → ℂ := Pi.single ⟨b, hb⟩ 1 with hδ
  have hentry : truncRes z a b k h = (T⁻¹ *ᵥ (δ - v)) ⟨a, ha⟩ + (φ : Hil M) a := by
    rw [truncRes, dite_eq_left ⟨g, ha, hb⟩, Matrix.mulVec_sub, hinv, Pi.sub_apply, hδ, Matrix.mulVec_single_one]
    change T⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ = T⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ - (φ : Hil M) a + (φ : Hil M) a
    rw [sub_add_cancel]
  set w : Hil M := basisVec b.1 b.2 - ψ with hw
  have hwn : ‖w‖ < ε * |z.im| / 3 := by
    rw [hw, norm_sub_rev]
    exact hφ
  have hres2 : R ψ = (φ : Hil M) := by
    have hmem : (φ : Hil M) ∈ (hamOp h).closure.domain := (hamOp h).le_closure.1 φ.2
    have e : (hamOp h).closure ⟨φ, hmem⟩ = hamOp h φ := ((hamOp h).le_closure.2 rfl).symm
    have k := hres.2 ⟨φ, hmem⟩
    rwa [e] at k
  have hlim : ⟪basisVec a.1 a.2, R (basisVec b.1 b.2)⟫_ℂ = ⟪basisVec a.1 a.2, R w⟫_ℂ + (φ : Hil M) a := by
    have e : basisVec b.1 b.2 = w + ψ := by rw [hw, sub_add_cancel]
    rw [e, map_add, inner_add_right, hres2]
    congr 1
    rw [basisVec, lp.inner_single_left]
    simp
  have h1 : ‖(T⁻¹ *ᵥ (δ - v)) ⟨a, ha⟩‖ ≤ |z.im|⁻¹ * ‖w‖ := by
    refine (hbound (δ - v) ⟨a, ha⟩).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hzi.le))
    have hwc : ∀ i : ball M k, (δ - v) i = w i.1 := by
      intro i
      rw [hw, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, basisVec, lp.single_apply, hδ, Pi.single_apply,
        Pi.single_apply]
      congr 1
      exact ite_congr (propext Subtype.ext_iff) (fun _ => rfl) fun _ => rfl
    have hsq : ‖WithLp.toLp 2 (δ - v)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have k1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) w (ball M k)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at k1
      refine le_trans (le_of_eq ?_) k1
      rw [← Finset.sum_coe_sort (ball M k) fun d => ‖w d‖ ^ 2]
      exact Finset.sum_congr rfl fun i _ => by rw [← hwc]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have h2 : ‖⟪basisVec a.1 a.2, R w⟫_ℂ‖ ≤ |z.im|⁻¹ * ‖w‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have e : ‖basisVec a.1 a.2‖ = 1 := by
      rw [basisVec, lp.norm_single (by norm_num)]
      exact norm_one
    rw [e, one_mul]
    exact (R.le_opNorm w).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [dist_eq_norm, hentry, hlim, add_sub_add_right_eq_sub]
  have h3 : |z.im|⁻¹ * ‖w‖ < ε / 3 := by
    rw [inv_mul_lt_iff₀ hzi]
    exact hwn.trans_eq (by ring)
  exact (norm_sub_le _ _).trans_lt (by linarith only [h1, h2, h3, hε])

lemma res_eq {h : Mat M} (g : Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (a b : Site × Fin M) :
    res z a b h = ⟪basisVec a.1 a.2, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec b.1 b.2)⟫_ℂ :=
  (tendsto_truncRes g hΦ hz a b).limUnder_eq

lemma measurable_res {z : ℂ} (hz : z.im ≠ 0) (a b : Site × Fin M) : Measurable (res z a b) := by
  have key : ∀ h : Mat M, Tendsto (fun k => truncRes z a b k h) atTop (𝓝 (res z a b h)) := by
    intro h
    by_cases g : Good h
    · obtain ⟨Φ, hΦ⟩ := g.exists_calculus
      rw [res_eq g hΦ hz]
      exact tendsto_truncRes g hΦ hz a b
    · have e : (fun k => truncRes z a b k h) = fun _ => (0 : ℂ) := funext fun k => dite_eq_right fun c => g c.1
      rw [res, e, tendsto_const_nhds.limUnder_eq]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable (measurable_truncRes z a b) (tendsto_pi_nhds.2 key)

/-- The diagonal block `G_xx(z)` of the resolvent, as a function of the matrix alone. -/
noncomputable def resBlock (z : ℂ) (x : Site) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => res z (x, o) (x, o') h

lemma resBlock_eq {h : Mat M} (g : Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (x : Site) :
    resBlock z x h = latticeResolventBlock Φ z x x := by
  ext o o'
  exact res_eq g hΦ hz (x, o) (x, o')

/-- **The law (H) given `c` is the law of the Brownian realization** at time one (§15). -/
lemma hamLaw_eq_map_latticeBM {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) :
    hamLaw M c = P.map fun ω => latticeBM c W 1 ω := by
  have : IsProbabilityMeasure P := hW.1
  have hWm : ∀ ι, Measurable (W ι 1) := fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hlaw := QD.Lib.LatticeNoise.map_field_noise (c := fun _ => c) (μ := Measure.dirac c) hW
    measurable_const (by rw [Measure.map_const, measure_univ, one_smul]) one_pos
  set X : Ω → Input M := fun ω => (c, fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ)) with hX
  have hXm : Measurable X := measurable_const.prodMk (Measurable.of_eval fun ι => (hWm ι).div_const _)
  have h2 : P.map (fun ω => fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ)) =
      Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1 := by
    have h := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd hXm, inputLaw, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h
  have e : (fun ω => latticeBM c W 1 ω) =
      QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ) := by
    funext ω
    have e1 : (fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ)) = fun ι => W ι 1 ω := by
      funext ι
      simp
    change _ = QD.Lib.LatticeNoise.noiseMatrix c fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ)
    rw [e1]
    rfl
  rw [e, ← Measure.map_map (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c)
    (Measurable.of_eval fun ι => (hWm ι).div_const _), h2, QD.Lib.LatticeNoise.hamLaw_eq_map_noise]

/-- **The law of `H`** is the image of the law of `c` times independent standard Gaussians: the mixture of the conditional
laws. -/
lemma map_eq_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) : P.map H =
      ((P.map c).prod (Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1)).map
        fun p => QD.Lib.LatticeNoise.noiseMatrix p.1 p.2 := by
  refine Measure.ext fun B hB => ?_
  have h := hH.2.2 Set.univ B MeasurableSet.univ hB
  rw [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ] at h
  rw [Measure.map_apply hH.2.1 hB, Measure.map_apply QD.Lib.LatticeNoise.measurable_noiseMatrix hB,
    Measure.prod_apply (QD.Lib.LatticeNoise.measurable_noiseMatrix hB), h]
  refine lintegral_congr fun c' => ?_
  rw [QD.Lib.LatticeNoise.hamLaw_eq_map_noise,
    Measure.map_apply (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c') hB]
  rfl

lemma ae_mem_of_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) {S : Set (Mat M)} (hS : MeasurableSet S)
    (h : ∀ᵐ cf ∂(P.map c), ∀ᵐ h ∂(hamLaw M cf), h ∈ S) : ∀ᵐ w ∂P, H w ∈ S := by
  refine ae_of_ae_map (p := fun h => h ∈ S) hH.2.1.aemeasurable ?_
  change P.map H Sᶜ = 0
  have hm : Measurable fun p : Cond × (LatticeDirection M → ℝ) => QD.Lib.LatticeNoise.noiseMatrix p.1 p.2 :=
    QD.Lib.LatticeNoise.measurable_noiseMatrix
  rw [map_eq_mixture hH, Measure.map_apply hm hS.compl, Measure.measure_prod_null (hm hS.compl)]
  filter_upwards [h] with cf k
  rw [QD.Lib.LatticeNoise.hamLaw_eq_map_noise] at k
  exact (ae_map_iff (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf).aemeasurable hS).1 k

/-- The logarithmic growth of the blocks (Proposition 15.1) gives that of the entries. -/
lemma good_of_growth {h : Mat M} (hherm : ∀ a b, h b a = conj (h a b))
    (hstar : ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → h a b = 0)
    (hgr : ∃ CH : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y : Site, ((supDist x 0 : ℝ) ≤ R ∨ (supDist y 0 : ℝ) ≤ R) →
      matOpNorm (Matrix.of fun o o' => h (x, o) (y, o')) ≤ CH * √(Real.log (2 + R))) : Good h := by
  obtain ⟨CH, hCH⟩ := hgr
  obtain ⟨n, hn⟩ := exists_nat_ge CH
  refine ⟨hherm, hstar, n, fun a b => ?_⟩
  have h1 := hCH (max 1 (supDist a.1 0 : ℝ)) (le_max_left _ _) a.1 b.1 (Or.inl (le_max_right _ _))
  have h2 := QD.Lib.Walk.norm_entry_le_norm (Matrix.of fun o o' => h (a.1, o) (b.1, o')) a.2 b.2
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)))

end QD.Lib.ResolventLimit
