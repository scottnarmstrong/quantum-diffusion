module

public import QD.Lib.ResolventLimit
public import QD.Lib.LatticeNoise
public import QD.Lib.MatImPart
public import QD.Lib.LatticeSupport
public import QD.Lib.WalkTranslate
public import QD.Defs.Setting.Boundary
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 17.5: translations of the lattice matrix and the boundary trace as a function of the matrix

proof of Lemma 17.5 ("By (C1) and the conditional law (H), the expectation of the boundary trace is the same at every
site"). The translate `τ_y H` of the matrix is the matrix of the translated inputs; the resolvent block of `τ_y H` at the origin is
the block of `H` at `y`; `bdry E H` is the boundary block `G_00(E+i0)` as a measurable function of `H`.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate NNReal

namespace QD.M12Mass

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

variable {M : ℕ}

/-- The translate `τ_y H` of a lattice matrix. -/
def shiftMat (y : Site) (h : Mat M) : Mat M := fun a b => h (a.1 + y, a.2) (b.1 + y, b.2)

/-- The matrix of the translated inputs is the translate of the matrix. -/
lemma noise_inputShift (y : Site) (ω : Input M) :
    QD.Lib.LatticeNoise.noiseMatrix (inputShift y ω).1 (inputShift y ω).2 =
      shiftMat y (QD.Lib.LatticeNoise.noiseMatrix ω.1 ω.2) := by
  funext a b
  have h1 : ∀ j : Fin 3, (b.1 + y = a.1 + y + coordVec j) = (b.1 = a.1 + coordVec j) := fun j => by
    rw [add_right_comm, add_left_inj]
  have h2 : ∀ j : Fin 3, (a.1 + y = b.1 + y + coordVec j) = (a.1 = b.1 + coordVec j) := fun j => by
    rw [add_right_comm, add_left_inj]
  simp only [QD.Lib.LatticeNoise.noiseMatrix, latticeBM, shiftMat, inputShift, LatticeDirection.shift,
    QD.Lib.WalkTranslate.walk_translate,
    add_left_inj, h1, h2]

/-- The lattice matrix at time one is the matrix of the values `W_ι(1)`. -/
lemma latticeBM_eq_noise {Ω : Type*} (c : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    latticeBM c W 1 ω = QD.Lib.LatticeNoise.noiseMatrix c fun ι => W ι 1 ω := by
  unfold QD.Lib.LatticeNoise.noiseMatrix latticeBM
  rfl

/-- A finitely supported vector read at the translated sites. -/
lemma exists_shiftVec (y : Site) (φ : Hil M) (F : Finset (Site × Fin M)) (hF : ∀ a, a ∉ F → φ a = 0) :
    ∃ φs : Hil M, φs ∈ finSupp M ∧ ∀ a : Site × Fin M, φs a = φ (a.1 + y, a.2) := by
  classical
  refine ⟨vec (F.image fun a => (a.1 - y, a.2)) (fun a => φ (a.1 + y, a.2)), vec_mem _ _, fun a => ?_⟩
  rw [vec_apply]
  split_ifs with h
  · rfl
  · refine (hF _ fun k => h (Finset.mem_image.2 ⟨_, k, ?_⟩)).symm
    simp only [add_sub_cancel_right]

/-- Reading a vector at translated sites keeps its norm. -/
lemma norm_eq_of_shift (y : Site) {f g : Hil M} (h : ∀ a : Site × Fin M, f a = g (a.1 + y, a.2)) : ‖f‖ = ‖g‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  rw [← (Equiv.prodCongr (Equiv.addRight y) (Equiv.refl (Fin M))).tsum_eq fun a => ‖g a‖ ^ (2 : ENNReal).toReal]
  exact tsum_congr fun a => by
    rw [h a]
    rfl

/-- One approximation of a diagonal-site entry of the resolvent by a finitely supported vector. -/
lemma entry_near {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ}
    (hz : z.im ≠ 0) (a b : Site × Fin M) (φ : (hamOp h).domain) :
    ‖⟪basisVec a.1 a.2, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec b.1 b.2)⟫_ℂ - (φ : Hil M) a‖ ≤
      |z.im|⁻¹ * ‖(hamOp h φ - z • (φ : Hil M)) - basisVec b.1 b.2‖ := by
  obtain ⟨hres, hnorm, -, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent SelfAdjointResolvent.proof hΦ hz
  set R : Hil M →L[ℂ] Hil M := Φ fun s => ((s : ℂ) - z)⁻¹ with hR
  set ψ : Hil M := hamOp h φ - z • (φ : Hil M) with hψ
  have hmem : (φ : Hil M) ∈ (hamOp h).closure.domain := (hamOp h).le_closure.1 φ.2
  have e : (hamOp h).closure ⟨φ, hmem⟩ = hamOp h φ := ((hamOp h).le_closure.2 rfl).symm
  have hRψ : R ψ = (φ : Hil M) := by
    have k := hres.2 ⟨φ, hmem⟩
    rwa [e] at k
  have hent : ⟪basisVec a.1 a.2, (φ : Hil M)⟫_ℂ = (φ : Hil M) a := by
    rw [basisVec, lp.inner_single_left]
    simp
  have hone : ‖basisVec a.1 a.2‖ = 1 := by
    rw [basisVec, lp.norm_single (by norm_num)]
    exact norm_one
  rw [← hent, ← hRψ, ← inner_sub_right, ← map_sub, norm_sub_rev ψ]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hone, one_mul]
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- **Translation covariance of the resolvent**: the block of `τ_y H` at the origin is the block of `H` at `y`. -/
lemma block_shift {h : Mat M} {y : Site} (g : QD.Lib.ResolventLimit.Good h) {Φ Φs : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hΦs : IsBorelCalculus (hamOp (shiftMat y h)).closure Φs)
    (gs : QD.Lib.ResolventLimit.Good (shiftMat y h)) {z : ℂ} (hz : z.im ≠ 0) :
    latticeResolventBlock Φs z 0 0 = latticeResolventBlock Φ z y y := by
  ext o o'
  change ⟪basisVec (0 : Site) o, Φs (fun s => ((s : ℂ) - z)⁻¹) (basisVec 0 o')⟫_ℂ =
    ⟪basisVec y o, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y o')⟫_ℂ
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add, dist_eq_norm]
  have hzi : 0 < |z.im| := abs_pos.2 hz
  obtain ⟨φ, hφ⟩ := exists_approx hΦ hz (basisVec y o') (show 0 < ε * |z.im| / 2 by positivity)
  have hfin : (Function.support ((φ : Hil M) : Site × Fin M → ℂ)).Finite := φ.2
  set F := hfin.toFinset with hF
  have hF0 : ∀ c, c ∉ F → (φ : Hil M) c = 0 := fun c hc => by
    by_contra k
    exact hc (hfin.mem_toFinset.2 k)
  obtain ⟨φs, hmem, hφs⟩ := exists_shiftVec y (φ : Hil M) F hF0
  set Fs : Finset (Site × Fin M) := F.image fun a => (a.1 - y, a.2) with hFs
  have hFs0 : ∀ c, c ∉ Fs → φs c = 0 := by
    intro c hc
    rw [hφs]
    refine hF0 _ fun k => hc (Finset.mem_image.2 ⟨_, k, ?_⟩)
    simp only [add_sub_cancel_right]
  set ψ : Hil M := hamOp h φ - z • (φ : Hil M) with hψ
  set ψs : Hil M := hamOp (shiftMat y h) ⟨φs, hmem⟩ - z • φs with hψs
  have hψψ : ∀ a : Site × Fin M, ψs a = ψ (a.1 + y, a.2) := by
    intro a
    rw [hψs, hψ, lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
      Pi.smul_apply, hφs a, hamOp_apply gs.near_zero ⟨φs, hmem⟩ Fs hFs0 a, hamOp_apply g.near_zero φ F hF0 (a.1 + y, a.2)]
    congr 1
    rw [hFs, Finset.sum_image]
    · refine Finset.sum_congr rfl fun d _ => ?_
      change h (a.1 + y, a.2) (d.1 - y + y, d.2) * φs (d.1 - y, d.2) = h (a.1 + y, a.2) d * (φ : Hil M) d
      rw [hφs, sub_add_cancel]
    · intro u _ v _ huv
      simp only [Prod.mk.injEq, sub_left_inj] at huv
      exact Prod.ext huv.1 huv.2
  have hdiff : ‖ψs - basisVec (0 : Site) o'‖ = ‖ψ - basisVec y o'‖ := by
    refine norm_eq_of_shift y fun a => ?_
    change ψs a - (basisVec (0 : Site) o' : Hil M) a =
      ψ (a.1 + y, a.2) - (basisVec y o' : Hil M) (a.1 + y, a.2)
    rw [hψψ]
    congr 1
    rw [basisVec, basisVec, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [Prod.ext_iff, Prod.ext_iff]
    change (a.1 = 0 ∧ a.2 = o') ↔ (a.1 + y = y ∧ a.2 = o')
    rw [add_eq_right]
  have h1 := entry_near hΦ hz (y, o) (y, o') φ
  have h2 := entry_near hΦs hz (0, o) (0, o') ⟨φs, hmem⟩
  have h3 : (⟨φs, hmem⟩ : (hamOp (shiftMat y h)).domain).1 (0, o) = (φ : Hil M) (y, o) := by
    rw [hφs, zero_add]
  change ‖_ - (⟨φs, hmem⟩ : (hamOp (shiftMat y h)).domain).1 (0, o)‖ ≤ |z.im|⁻¹ * ‖ψs - basisVec (0 : Site) o'‖ at h2
  rw [h3, hdiff] at h2
  have h4 : |z.im|⁻¹ * ‖ψ - basisVec y o'‖ ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hzi]
    exact hφ.le.trans_eq (by ring)
  have key := norm_sub_le_norm_sub_add_norm_sub
    ⟪basisVec (0 : Site) o, Φs (fun s => ((s : ℂ) - z)⁻¹) (basisVec 0 o')⟫_ℂ ((φ : Hil M) (y, o))
    ⟪basisVec y o, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y o')⟫_ℂ
  rw [norm_sub_rev ((φ : Hil M) (y, o))] at key
  exact key.trans ((add_le_add (h2.trans h4) (h1.trans h4)).trans_eq (add_halves ε))

/-- The translate of a matrix of the good set is in the good set. -/
lemma good_shiftMat {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (y : Site) : QD.Lib.ResolventLimit.Good (shiftMat y h) := by
  obtain ⟨n, hn⟩ := g.growth
  set d : ℝ := (supDist y 0 : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_ge (√(1 + Real.log (1 + d)))
  refine ⟨fun a b => g.herm _ _, fun a b hab => g.star _ _ fun k => hab ?_, n * k, fun a b => ?_⟩
  · simp only [QD.Lib.LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, add_left_inj, add_sub_right_comm, add_right_comm _ y] at k ⊢
    exact k
  have htri : (supDist (a.1 + y) 0 : ℝ) ≤ supDist a.1 0 + d := by
    have h1 : supDist (a.1 + y) 0 ≤ supDist a.1 0 + supDist y 0 := by
      refine Finset.sup_le fun i _ => ?_
      have k1 : (a.1 i - (0 : Site) i).natAbs ≤ supDist a.1 0 :=
        Finset.le_sup (f := fun i => (a.1 i - (0 : Site) i).natAbs) (Finset.mem_univ i)
      have k2 : (y i - (0 : Site) i).natAbs ≤ supDist y 0 :=
        Finset.le_sup (f := fun i => (y i - (0 : Site) i).natAbs) (Finset.mem_univ i)
      simp only [Pi.add_apply, Pi.zero_apply, sub_zero] at k1 k2 ⊢
      omega
    rw [hd]
    exact_mod_cast h1
  set m : ℝ := max 1 (supDist a.1 0 : ℝ) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hL1 : 1 ≤ Real.log (2 + m) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hld : 0 ≤ Real.log (1 + d) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + max 1 (supDist (a.1 + y) 0 : ℝ)) ≤ (1 + Real.log (1 + d)) * Real.log (2 + m) := by
    have h1 : 2 + max 1 (supDist (a.1 + y) 0 : ℝ) ≤ (2 + m) * (1 + d) := by
      have h2 : max 1 (supDist (a.1 + y) 0 : ℝ) ≤ m + d :=
        max_le (by linarith) (htri.trans (add_le_add (le_max_right _ _) le_rfl))
      nlinarith
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith
  refine (hn (a.1 + y, a.2) (b.1 + y, b.2)).trans ?_
  change (n : ℝ) * √(Real.log (2 + max 1 (supDist (a.1 + y) 0 : ℝ))) ≤ ((n * k : ℕ) : ℝ) * √(Real.log (2 + m))
  rw [Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine (Real.sqrt_le_sqrt hlog).trans ?_
  rw [Real.sqrt_mul (by linarith)]
  exact mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)

/-- The parameter `E + i/(n+1)`. -/
noncomputable def pt (E : ℝ) (n : ℕ) : ℂ := (E : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

lemma pt_im (E : ℝ) (n : ℕ) : (pt E n).im = 1 / ((n : ℝ) + 1) := by
  rw [pt, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma pt_im_ne (E : ℝ) (n : ℕ) : (pt E n).im ≠ 0 := by
  rw [pt_im]
  positivity

/-- The boundary block `G_00(E+i0)` as a function of the matrix alone. -/
noncomputable def bdry (E : ℝ) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => limUnder atTop fun n : ℕ => res (pt E n) (0, o) (0, o') h

/-- The imaginary part of the normalized boundary trace, `Im tr G_00(E+i0) / M`, as a function of the matrix. -/
noncomputable def bT (E : ℝ) (h : Mat M) : ℝ := ((bdry E h).trace).im / M

lemma measurable_bT (E : ℝ) : Measurable (bT (M := M) E) := by
  have h : ∀ o o' : Fin M, Measurable fun h : Mat M => bdry E h o o' := fun o o' =>
    (MeasureTheory.StronglyMeasurable.limUnder (l := atTop) fun n : ℕ =>
      (measurable_res (pt_im_ne E n) (0, o) (0, o')).stronglyMeasurable).measurable
  unfold bT Matrix.trace Matrix.diag
  exact (Complex.measurable_im.comp (Finset.measurable_fun_sum _ fun o _ => h o o)).div_const _

lemma bdry_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} {B : Matrix (Fin M) (Fin M) ℂ} (hB : IsBoundaryBlock Φ E 0 0 B) :
    bdry E h = B := by
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity⟩
  have ht := hB.comp hs
  ext o o'
  have ho : Tendsto (fun n : ℕ => res (pt E n) (0, o) (0, o') h) atTop (𝓝 (B o o')) := by
    refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht o) o').congr fun n => ?_
    exact (res_eq g hΦ (pt_im_ne E n) (0, o) (0, o')).symm
  exact ho.limUnder_eq

/-- `Im tr B / M` of the boundary block at `y` is `bT` of the translated matrix. -/
lemma bT_shift {h : Mat M} {y : Site} (g : QD.Lib.ResolventLimit.Good h) (gs : QD.Lib.ResolventLimit.Good (shiftMat y h)) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} {B : Matrix (Fin M) (Fin M) ℂ} (hB : IsBoundaryBlock Φ E y y B) :
    bT E (shiftMat y h) = (B.trace).im / M := by
  obtain ⟨Φs, hΦs⟩ := gs.exists_calculus
  have hBs : IsBoundaryBlock Φs E 0 0 B := by
    refine Tendsto.congr' ?_ hB
    filter_upwards [self_mem_nhdsWithin] with η hη
    refine (block_shift g hΦ hΦs gs ?_).symm
    simpa using ne_of_gt hη
  rw [bT, bdry_eq gs hΦs hBs]

/-- `tr (Im B) = Im tr B`. -/
lemma re_trace_matImPart (B : Matrix (Fin M) (Fin M) ℂ) : (matImPart B).trace.re = (B.trace).im := by
  have h : (matImPart B).trace = (2 * Complex.I)⁻¹ * (B.trace - conj B.trace) := by
    rw [matImPart, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, smul_eq_mul]
    rfl
  have e : (matImPart B).trace = ((B.trace).im : ℂ) := by
    rw [h, Complex.sub_conj]
    push_cast
    field_simp
  rw [e, Complex.ofReal_re]

end QD.M12Mass
