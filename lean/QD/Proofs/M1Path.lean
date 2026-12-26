module

public import QD.Statements.M1.M1Path
public import QD.Statements.M1.Stability
public import QD.Lib.Resolvent
public import QD.Lib.BlockDecay
public import QD.Lib.ShiftedArg
public import QD.Lib.WardIdentity
public import QD.Lib.Walk
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Instances.Matrix

/-!
# Proof of Lemma 5.3

A solution of (5.1) with `Im z + τ S Im g ≥ c'` and an invertible Jacobian is unique at
each time (Proposition 5.1; `Im g ≥ 0` by the Ward identity). The set of pairs `(t, g)` that satisfy the two inequalities is
compact,
so the solution is continuous on a closed set of times. Where both inequalities are strict, the implicit function theorem in
`(H', z, τ)` gives solutions at all nearby times.
-/

public section

open scoped Matrix ComplexOrder Topology Matrix.Norms.L2Operator
open Filter

namespace QD.M1Path

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The implicit function theorem for the trace equation in all of `(H', z, τ)`. -/
lemma exists_branch_param (S : Matrix σ σ ℝ) (x₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) (g₀ : σ → ℂ)
    (hA : IsUnit (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀))
    (hsol : g₀ = QD.Lib.Resolvent.traceMap x₀.1 S x₀.2 g₀)
    (hJ : IsUnit (1 - x₀.2.2 • (twoRes (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹
      (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹ * cplx S))) :
    ∃ ψ : Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ) → (σ → ℂ), ψ x₀ = g₀ ∧ ContinuousAt ψ x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ψ x = QD.Lib.Resolvent.traceMap x.1 S x.2 (ψ x) := by
  set F : (Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) × (σ → ℂ) → (σ → ℂ) :=
    fun q => q.2 - QD.Lib.Resolvent.traceMap q.1.1 S q.1.2 q.2 with hF
  have harg : ContDiff ℂ 1 fun q : (Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) × (σ → ℂ) =>
      QD.Lib.Resolvent.arg q.1.1 S q.1.2 q.2 := by
    have h0 : ContDiff ℂ 1 fun q : (Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) × (σ → ℂ) =>
        q.1.1 + QD.Lib.Resolvent.arg 0 S q.1.2 q.2 :=
      (contDiff_fst.comp contDiff_fst).add
        ((QD.Lib.Resolvent.contDiff_arg (M := M) 0 S).comp
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    have e : (fun q : (Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) × (σ → ℂ) =>
          QD.Lib.Resolvent.arg q.1.1 S q.1.2 q.2) = fun q => q.1.1 + QD.Lib.Resolvent.arg 0 S q.1.2 q.2 := by
      funext q
      simp only [QD.Lib.Resolvent.arg]
      abel
    rw [e]
    exact h0
  have hcd : ContDiffAt ℂ 1 F (x₀, g₀) := by
    have hinv : ContDiffAt ℂ 1 (fun q : (Matrix (σ × Fin M) (σ × Fin M) ℂ × (ℂ × ℂ)) × (σ → ℂ) =>
        (QD.Lib.Resolvent.arg q.1.1 S q.1.2 q.2)⁻¹) (x₀, g₀) := by
      have h1 : ContDiffAt ℂ 1 Ring.inverse (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀) := by
        obtain ⟨u, hu⟩ := hA
        rw [← hu]
        exact contDiffAt_ringInverse ℂ u
      simp only [Matrix.nonsing_inv_eq_ringInverse]
      exact h1.comp (x₀, g₀) harg.contDiffAt
    refine contDiffAt_snd.sub (contDiffAt_pi.2 fun y => contDiffAt_const.mul (ContDiffAt.sum fun a _ => ?_))
    exact ((Matrix.entryLinearMap ℂ ℂ ((y, a) : σ × Fin M) (y, a)).toContinuousLinearMap.contDiff.contDiffAt).comp
      (x₀, g₀) hinv
  have hd := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℂ F (x₀, g₀) with hL
  set J := 1 - x₀.2.2 • (twoRes (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹
      (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹ * cplx S) with hJdef
  have hpart : ∀ v : σ → ℂ, (L ∘L ContinuousLinearMap.inr ℂ _ (σ → ℂ)) v = J *ᵥ v := by
    intro v
    have hline : HasDerivAt (fun r : ℂ => (x₀, g₀ + r • v)) (0, v) 0 :=
      (hasDerivAt_const (0 : ℂ) x₀).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add g₀)
    have hd' : HasFDerivAt F L (x₀, g₀ + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact hd
    have h1 := hd'.comp_hasDerivAt (0 : ℂ) hline
    have h2 : HasDerivAt (fun r : ℂ => g₀ + r • v - QD.Lib.Resolvent.traceMap x₀.1 S x₀.2 (g₀ + r • v))
        (v - (x₀.2.2 • (twoRes (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹
          (QD.Lib.Resolvent.arg x₀.1 S x₀.2 g₀)⁻¹ * cplx S)) *ᵥ v) 0 := by
      refine HasDerivAt.sub ?_ (QD.Lib.Resolvent.hasDerivAt_traceMap x₀.1 S x₀.2 g₀ v hA)
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add g₀
    rw [hJdef, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact h1.unique h2
  have hinvt : (L ∘L ContinuousLinearMap.inr ℂ _ (σ → ℂ)).IsInvertible := by
    have hinj : Function.Injective (L ∘L ContinuousLinearMap.inr ℂ _ (σ → ℂ)).toLinearMap := by
      intro a b hab
      refine Matrix.mulVec_injective_iff_isUnit.2 hJ ?_
      rw [← hpart, ← hpart]
      exact hab
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  set ψ := hcd.implicitFunction one_ne_zero hinvt with hψ
  have h0 : F (x₀, g₀) = 0 := sub_eq_zero.2 hsol
  refine ⟨ψ, hcd.implicitFunction_apply_self one_ne_zero hinvt,
    (hcd.contDiffAt_implicitFunction one_ne_zero hinvt).continuousAt, ?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction one_ne_zero hinvt] with x hx
  rw [h0, ← hψ] at hx
  exact sub_eq_zero.1 hx

/-- The Ward identity gives `Im g ≥ 0` for a solution with `Im z + τ S Im g ≥ 0`. -/
lemma im_nonneg_of_solves {Λ : Finset (Fin 3 → ℤ)} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian)
    {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ} (h : SolvesShifted H' S s z g)
    (hd : ∀ x, 0 ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) (x : Λ) : 0 ≤ (g x).im := by
  have hw := (QD.Lib.ward_matrix _ _ h.1 (QD.Lib.ShiftedArg.arg_sub_conj H' hH S s z g)).2
  rw [h.2 x, siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
  set G := (shiftedArg H' S s z g)⁻¹ with hG
  change 0 ≤ (G (x, a) (x, a)).im
  have h1 : matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) := by
    simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.star_def, Complex.sub_conj]
    push_cast
    field_simp
  have h2 : (((G (x, a) (x, a)).im : ℝ) : ℂ) =
      ((∑ q : Λ × Fin M, (z.im + (1 - s) * (S *ᵥ fun y => (g y).im) q.1) * Complex.normSq (G (x, a) q) : ℝ) : ℂ) := by
    rw [← h1, hw, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [orbDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul,
      ← Complex.mul_conj]
    ring
  rw [Complex.ofReal_inj.1 h2]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (hd q.1) (Complex.normSq_nonneg _)

/-- A closed form of the condition `‖J⁻¹‖ ≤ C` on an invertible matrix. -/
lemma isUnit_inv_le_iff {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (C : ℝ) (hC : 0 ≤ C) :
    IsUnit J ∧ matOpNorm J⁻¹ ≤ C ↔ ∀ v : EuclideanSpace ℂ n, ‖v‖ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) J v‖ := by
  have inv_left : IsUnit J → ∀ v : EuclideanSpace ℂ n,
      Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) J v) = v := by
    intro hu v
    have h : Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) J = 1 := by
      rw [← map_mul, Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).1 hu), map_one]
    exact congrArg (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n => T v) h
  constructor
  · rintro ⟨hu, hn⟩ v
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹).le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) J v)
    rw [inv_left hu] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  · intro h
    have hu : IsUnit J := by
      refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => sub_eq_zero.1 ?_
      have h0 := h (WithLp.toLp 2 (a - b))
      have e : Matrix.toEuclideanCLM (𝕜 := ℂ) J (WithLp.toLp 2 (a - b)) = 0 := by
        rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_sub, hab, sub_self, WithLp.toLp_zero]
      rw [e, norm_zero, mul_zero, norm_le_zero_iff, WithLp.toLp_eq_zero] at h0
      exact h0
    refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_⟩
    have e : Matrix.toEuclideanCLM (𝕜 := ℂ) J (Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹ w) = w := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) J * Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹ = 1 := by
        rw [← map_mul, Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).1 hu), map_one]
      exact congrArg (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n => T w) h1
    have h2 := h (Matrix.toEuclideanCLM (𝕜 := ℂ) J⁻¹ w)
    rwa [e] at h2

/-- **Lemma 5.3** from Proposition 5.1. -/
theorem proof : QD.Stability.Stmt → QD.M1Path.Stmt := by
  intro hStab cstar hc0 hc12 Λ hΛ c hc hdeg M hM Hp zp sp hHc hzc hsc hstd c' C' hc' S Jac lower Ok OkStrict Branch
    g₀ hB0
  have hsol : ∀ t g, Branch t g → SolvesShifted (Hp t) S (sp t) (zp t) g := by
    rintro t g (⟨_, h⟩ | ⟨him, h⟩)
    · exact h.2.1
    · have e : (((zp t).re : ℝ) : ℂ) = zp t := Complex.ext rfl (by simp [him])
      have h' := h.2.1
      rwa [e] at h'
  have hbranch : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g, SolvesShifted (Hp t) S (sp t) (zp t) g → Ok t g → Branch t g := by
    intro t ht g hg hok
    obtain ⟨hHt, -, hs1, hz, hreal⟩ := hstd t ht
    have hlow : ∀ x, 0 < (zp t).im + (1 - sp t) * (S *ᵥ fun y => (g y).im) x := fun x => hc'.trans_le (hok.1 x)
    rcases hz.lt_or_eq with h | h
    · exact Or.inl ⟨h, h, hg, fun x => im_nonneg_of_solves hHt hg (fun y => (hlow y).le) x⟩
    · have e : (((zp t).re : ℝ) : ℂ) = zp t := Complex.ext rfl (by simpa using h)
      have hs : sp t < 1 := hreal h.symm
      refine Or.inr ⟨h.symm, hs, by rw [e]; exact hg, fun x => ?_, by rw [e]; exact hok.2.1⟩
      have h1 := hlow x
      rw [← h, zero_add] at h1
      exact pos_of_mul_pos_right h1 (sub_nonneg.2 hs1)
  have huniq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g g', SolvesShifted (Hp t) S (sp t) (zp t) g → Ok t g →
      SolvesShifted (Hp t) S (sp t) (zp t) g' → Ok t g' → g = g' := by
    intro t ht g g' hg hok hg' hok'
    obtain ⟨hHt, hs0, hs1, -, -⟩ := hstd t ht
    obtain ⟨hup, -, hre⟩ := hStab cstar hc0 hc12 Λ hΛ c hc hdeg M hM (Hp t) hHt (sp t) hs0 hs1
    rcases hbranch t ht g hg hok with ⟨hz, h⟩ | ⟨hz, h⟩
    · rcases hbranch t ht g' hg' hok' with ⟨_, h'⟩ | ⟨hz', _⟩
      · exact (hup (zp t) hz).unique h h'
      · exact absurd hz' hz.ne'
    · rcases hbranch t ht g' hg' hok' with ⟨hz', _⟩ | ⟨_, h'⟩
      · exact absurd hz hz'.ne'
      · exact ((hre (sub_pos.2 h.1) _ g h).1 g' h').symm
  refine ⟨fun t₁ ht₁ g g' _ _ _ _ hg hg' t ht => ?_, fun hok0 => ?_⟩
  · have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₁.2⟩
    exact huniq t ht' _ _ (hg t ht).1 (hg t ht).2 (hg' t ht).1 (hg' t ht).2
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hstrict0 : OkStrict 0 g₀
  swap
  · refine ⟨0, h01, fun _ => g₀, continuousOn_const, rfl, fun t ht => ?_, Or.inr hstrict0⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact ⟨hB0, hok0⟩
  have hC' : 0 ≤ C' := (norm_nonneg _).trans hok0.2.2
  set K : Set (ℝ × (Λ → ℂ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ SolvesShifted (Hp p.1) S (sp p.1) (zp p.1) p.2 ∧ Ok p.1 p.2} with hK
  -- compactness of the set of solutions
  have hKc : IsCompact K := by
    set I : Set (ℝ × (Λ → ℂ)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ with hI
    have hIc : IsClosed I := isClosed_Icc.prod isClosed_univ
    have hfst : Set.MapsTo Prod.fst I (Set.Icc (0 : ℝ) 1) := fun p hp => hp.1
    have hH1 : ContinuousOn (fun p : ℝ × (Λ → ℂ) => Hp p.1) I := hHc.comp continuousOn_fst hfst
    have hz1 : ContinuousOn (fun p : ℝ × (Λ → ℂ) => zp p.1) I := hzc.comp continuousOn_fst hfst
    have hs1 : ContinuousOn (fun p : ℝ × (Λ → ℂ) => sp p.1) I := hsc.comp continuousOn_fst hfst
    have hτ1 : ContinuousOn (fun p : ℝ × (Λ → ℂ) => (((1 - sp p.1 : ℝ)) : ℂ)) I :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs1)
    have hlowc : ∀ x, ContinuousOn (fun p : ℝ × (Λ → ℂ) => lower p.1 p.2 x) I := by
      intro x
      refine (Complex.continuous_im.comp_continuousOn hz1).add ((continuousOn_const.sub hs1).mul ?_)
      refine Continuous.continuousOn ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    set A : Set (ℝ × (Λ → ℂ)) := I ∩ {p | ∀ x, c' ≤ lower p.1 p.2 x} with hA
    have hAc : IsClosed A := by
      have e : A = I ∩ ⋂ x, (I ∩ (fun p : ℝ × (Λ → ℂ) => lower p.1 p.2 x) ⁻¹' Set.Ici c') := by
        ext p
        simp only [hA, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, fun x => ⟨h.1, h.2 x⟩⟩, fun h => ⟨h.1, fun x => (h.2 x).2⟩⟩
      rw [e]
      exact hIc.inter (isClosed_iInter fun x => (hlowc x).preimage_isClosed_of_isClosed hIc isClosed_Ici)
    have hAI : A ⊆ I := Set.inter_subset_left
    have hunit : ∀ p ∈ A, IsUnit (shiftedArg (Hp p.1) S (sp p.1) (zp p.1) p.2) := fun p hp =>
      QD.Lib.Resolvent.isUnit_arg (hstd p.1 (hAI hp).1).1 _ _ _ fun x => hc'.trans_le (hp.2 x)
    have hargc : ContinuousOn (fun p : ℝ × (Λ → ℂ) => shiftedArg (Hp p.1) S (sp p.1) (zp p.1) p.2) I := by
      have hD : Continuous fun p : ℝ × (Λ → ℂ) =>
          (orbDiag (cplx S *ᵥ p.2) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
        unfold orbDiag
        refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact (hH1.sub (hz1.smul continuousOn_const)).sub (hτ1.smul hD.continuousOn)
    have hGc : ContinuousOn (fun p : ℝ × (Λ → ℂ) => shiftedResolvent (Hp p.1) S (sp p.1) (zp p.1) p.2) A := by
      intro p hp
      have h1 : ContinuousAt Inv.inv (shiftedArg (Hp p.1) S (sp p.1) (zp p.1) p.2) := by
        refine continuousAt_matrix_inv _ ?_
        have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (hunit p hp)
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet.ne_zero
      exact ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
        (f := fun p : ℝ × (Λ → ℂ) => shiftedArg (Hp p.1) S (sp p.1) (zp p.1) p.2) h1 ((hargc p (hAI hp)).mono hAI)
    have htwo : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => twoRes G G := by
      refine continuous_matrix fun x y => ?_
      unfold twoRes
      exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))
    have hJc : ContinuousOn (fun p : ℝ × (Λ → ℂ) => Jac p.1 p.2) A :=
      continuousOn_const.sub ((hτ1.mono hAI).smul
        ((htwo.comp_continuousOn hGc).mul continuousOn_const))
    have htr : ∀ x, ContinuousOn (fun p : ℝ × (Λ → ℂ) =>
        p.2 x - siteTrace (shiftedResolvent (Hp p.1) S (sp p.1) (zp p.1) p.2) x) A := by
      intro x
      have h1 : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTrace G x := by
        unfold siteTrace
        exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_id.matrix_elem _ _)
      exact ((continuous_apply x).comp continuous_snd).continuousOn.sub (h1.comp_continuousOn hGc)
    have hJv : ∀ v : EuclideanSpace ℂ Λ, ContinuousOn (fun p : ℝ × (Λ → ℂ) =>
        C' * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Jac p.1 p.2) v‖ - ‖v‖) A := by
      intro v
      have h1 : Continuous fun J : Matrix Λ Λ ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ) J v := by
        have e : (fun J : Matrix Λ Λ ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ) J v) =
            fun J => WithLp.toLp 2 (J *ᵥ v.ofLp) := by
          funext J
          rw [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp]
        rw [e]
        exact (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
      exact (continuousOn_const.mul (h1.comp_continuousOn hJc).norm).sub continuousOn_const
    have e : K = A ∩ (⋂ x, (A ∩ (fun p : ℝ × (Λ → ℂ) =>
          p.2 x - siteTrace (shiftedResolvent (Hp p.1) S (sp p.1) (zp p.1) p.2) x) ⁻¹' {0})) ∩
        ⋂ v : EuclideanSpace ℂ Λ, (A ∩ (fun p : ℝ × (Λ → ℂ) =>
          C' * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Jac p.1 p.2) v‖ - ‖v‖) ⁻¹' Set.Ici 0) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, sub_nonneg,
        sub_eq_zero]
      constructor
      · rintro ⟨hp, hg, hok⟩
        have hpA : p ∈ A := ⟨⟨hp, Set.mem_univ _⟩, hok.1⟩
        exact ⟨⟨hpA, fun x => ⟨hpA, hg.2 x⟩⟩, fun v => ⟨hpA, (isUnit_inv_le_iff _ _ hC').1 hok.2 v⟩⟩
      · rintro ⟨⟨hpA, htr'⟩, hJ'⟩
        exact ⟨hpA.1.1, ⟨hunit p hpA, fun x => (htr' x).2⟩, hpA.2,
          (isUnit_inv_le_iff _ _ hC').2 fun v => (hJ' v).2⟩
    have hKcl : IsClosed K := by
      rw [e]
      exact (hAc.inter (isClosed_iInter fun x => (htr x).preimage_isClosed_of_isClosed hAc isClosed_singleton)).inter
        (isClosed_iInter fun v => (hJv v).preimage_isClosed_of_isClosed hAc isClosed_Ici)
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : Λ → ℂ) c'⁻¹)).of_isClosed_subset hKcl ?_
    rintro p ⟨hp, hg, hok⟩
    refine ⟨hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (inv_nonneg.2 hc'.le)).2 fun x => ?_)⟩
    have hG : ‖shiftedResolvent (Hp p.1) S (sp p.1) (zp p.1) p.2‖ ≤ c'⁻¹ :=
      QD.Lib.BlockDecay.norm_shifted_le (hstd p.1 hp).1 S _ _ _ hg.1 hc' hok.1
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [hg.2 x, siteTrace, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (QD.Lib.Walk.norm_entry_le_norm _ (x, a) (x, a)).trans hG).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the solution as a function of time
  set D : Set ℝ := Prod.fst '' K with hD
  have hex : ∀ t ∈ D, ∃ g, (t, g) ∈ K := by
    rintro t ⟨p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  classical
  set G : ℝ → Λ → ℂ := fun t => if h : ∃ g, (t, g) ∈ K then h.choose else g₀ with hGdef
  have hGK : ∀ t ∈ D, (t, G t) ∈ K := by
    intro t ht
    have h := hex t ht
    simp only [hGdef, dite_eq_left h]
    exact h.choose_spec
  have hGu : ∀ t g, (t, g) ∈ K → t ∈ D ∧ G t = g := by
    intro t g h
    have htD : t ∈ D := ⟨(t, g), h, rfl⟩
    have h' := hGK t htD
    exact ⟨htD, huniq t h.1 _ _ h'.2.1 h'.2.2 h.2.1 h.2.2⟩
  have hGc : ContinuousOn G D := by
    rw [continuousOn_iff_isClosed]
    intro u hu
    refine ⟨Prod.fst '' (K ∩ Prod.snd ⁻¹' u),
      ((hKc.inter_right (hu.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨htu, htD⟩
      exact ⟨⟨(t, G t), ⟨hGK t htD, htu⟩, rfl⟩, htD⟩
    · rintro ⟨⟨p, ⟨hp, hpu⟩, rfl⟩, htD⟩
      refine ⟨?_, htD⟩
      rw [Set.mem_preimage, (hGu p.1 p.2 hp).2]
      exact hpu
  have h0K : ((0 : ℝ), g₀) ∈ K := ⟨h01, hsol 0 g₀ hB0, hok0⟩
  have hG0 : G 0 = g₀ := (hGu 0 g₀ h0K).2
  -- the set of good times is open
  have hopen : ∀ t g, (t, g) ∈ K → OkStrict t g →
      ∀ᶠ t' in 𝓝[Set.Icc (0 : ℝ) 1] t, t' ∈ D ∧ OkStrict t' (G t') := by
    intro t g htg hst
    obtain ⟨ht, hg, hok⟩ := htg
    set x : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ × (ℂ × ℂ) :=
      fun u => (Hp u, (zp u, ((1 - sp u : ℝ) : ℂ))) with hx
    have hτc : ContinuousWithinAt (fun u => ((1 - sp u : ℝ) : ℂ)) (Set.Icc 0 1) t :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.sub (hsc t ht))
    have hxc : ContinuousWithinAt x (Set.Icc 0 1) t := (hHc t ht).prodMk ((hzc t ht).prodMk hτc)
    obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_branch_param (M := M) S (x t) g hg.1 (funext hg.2) hok.2.1
    set g1 : ℝ → Λ → ℂ := fun u => ψ (x u) with hg1
    have hg1t : g1 t = g := hψ0
    have hg1c : ContinuousWithinAt g1 (Set.Icc 0 1) t := hψc.comp_continuousWithinAt hxc
    have hlowc : ∀ y, ContinuousWithinAt (fun u => lower u (g1 u) y) (Set.Icc 0 1) t := by
      intro y
      refine (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hzc t ht)).add
        ((continuousWithinAt_const.sub (hsc t ht)).mul ?_)
      have h1 : Continuous fun f : Λ → ℂ => (S *ᵥ fun w => (f w).im) y := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact h1.continuousAt.comp_continuousWithinAt hg1c
    have hlow : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, ∀ y, c' < lower u (g1 u) y := by
      refine eventually_all.2 fun y => (hlowc y).eventually (lt_mem_nhds ?_)
      change c' < lower t (g1 t) y
      rw [hg1t]
      exact hst.1 y
    have hargc : ContinuousWithinAt (fun u => shiftedArg (Hp u) S (sp u) (zp u) (g1 u)) (Set.Icc 0 1) t := by
      have hD : Continuous fun f : Λ → ℂ => (orbDiag (cplx S *ᵥ f) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
        unfold orbDiag
        refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact ((hHc t ht).sub ((hzc t ht).smul continuousWithinAt_const)).sub
        (hτc.smul (hD.continuousAt.comp_continuousWithinAt hg1c))
    have hunit0 : IsUnit (shiftedArg (Hp t) S (sp t) (zp t) (g1 t)) := by
      rw [hg1t]
      exact hg.1
    have hRc : ContinuousWithinAt (fun u => shiftedResolvent (Hp u) S (sp u) (zp u) (g1 u)) (Set.Icc 0 1) t := by
      have h1 : ContinuousAt Inv.inv (shiftedArg (Hp t) S (sp t) (zp t) (g1 t)) := by
        refine continuousAt_matrix_inv _ ?_
        have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit0
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet.ne_zero
      exact ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
        (f := fun u => shiftedArg (Hp u) S (sp u) (zp u) (g1 u)) h1 hargc
    have htwo : Continuous fun R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => twoRes R R := by
      refine continuous_matrix fun a b => ?_
      unfold twoRes
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))
    have hJc : ContinuousWithinAt (fun u => Jac u (g1 u)) (Set.Icc 0 1) t :=
      continuousWithinAt_const.sub (hτc.smul ((htwo.continuousAt.comp_continuousWithinAt hRc).mul
        continuousWithinAt_const))
    have hJ0 : IsUnit (Jac t (g1 t)) := by
      rw [hg1t]
      exact hok.2.1
    have hJu : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, IsUnit (Jac u (g1 u)) :=
      hJc.eventually (Units.isOpen.mem_nhds hJ0)
    have hJn : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, matOpNorm (Jac u (g1 u))⁻¹ < C' := by
      have h1 : ContinuousAt Inv.inv (Jac t (g1 t)) := by
        refine continuousAt_matrix_inv _ ?_
        have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hJ0
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet.ne_zero
      have h2 : ContinuousWithinAt (fun u => ‖(Jac u (g1 u))⁻¹‖) (Set.Icc 0 1) t :=
        (ContinuousAt.comp_continuousWithinAt (g := Inv.inv) (f := fun u => Jac u (g1 u)) h1 hJc).norm
      refine h2.eventually (gt_mem_nhds ?_)
      change ‖(Jac t (g1 t))⁻¹‖ < C'
      rw [hg1t]
      exact hst.2.2
    have heq : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, g1 u = QD.Lib.Resolvent.traceMap (x u).1 S (x u).2 (g1 u) :=
      Filter.Tendsto.eventually hxc hψ
    filter_upwards [hlow, hJu, hJn, heq, self_mem_nhdsWithin] with u h1 h2 h3 h4 hu
    have hun : IsUnit (shiftedArg (Hp u) S (sp u) (zp u) (g1 u)) :=
      QD.Lib.Resolvent.isUnit_arg (hstd u hu).1 _ _ _ fun y => hc'.trans (h1 y)
    have hK' : (u, g1 u) ∈ K := ⟨hu, ⟨hun, fun y => congrFun h4 y⟩, fun y => (h1 y).le, h2, h3.le⟩
    obtain ⟨huD, hGeq⟩ := hGu _ _ hK'
    refine ⟨huD, ?_⟩
    rw [hGeq]
    exact ⟨h1, h2, h3⟩
  have hmain : ∀ T ∈ Set.Icc (0 : ℝ) 1, Set.Icc 0 T ⊆ D → (T = 1 ∨ ¬ OkStrict T (G T)) →
      ∃ T ∈ Set.Icc (0 : ℝ) 1, ∃ g : ℝ → Λ → ℂ,
        ContinuousOn g (Set.Icc 0 T) ∧ g 0 = g₀ ∧ (∀ t ∈ Set.Icc 0 T, Branch t (g t) ∧ Ok t (g t)) ∧
          (T = 1 ∨ ¬ OkStrict T (g T)) := by
    intro T hT hsub hend
    refine ⟨T, hT, G, hGc.mono hsub, hG0, fun t ht => ?_, hend⟩
    have h := hGK t (hsub ht)
    exact ⟨hbranch t h.1 _ h.2.1 h.2.2, h.2.2⟩
  set B : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (t ∈ D ∧ OkStrict t (G t))} with hBdef
  have hgood : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ B → t ∈ D ∧ OkStrict t (G t) := fun t ht h =>
    not_not.1 fun h' => h ⟨ht, h'⟩
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine hmain 1 ⟨zero_le_one, le_rfl⟩ (fun t ht => (hgood t ht ?_).1) (Or.inl rfl)
    rw [hBe]
    exact Set.notMem_empty t
  have hBbdd : BddBelow B := ⟨0, fun b hb => hb.1.1⟩
  set T := sInf B with hTdef
  have hT : T ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨le_csInf ⟨b, hb⟩ fun b hb => hb.1.1, (csInf_le hBbdd hb).trans hb.1.2⟩
  have hbelow : ∀ t, 0 ≤ t → t < T → t ∈ D := fun t h0 h =>
    (hgood t ⟨h0, h.le.trans hT.2⟩ fun hb => (csInf_le hBbdd hb).not_gt h).1
  -- a good neighbourhood of a time forces the infimum of the bad times beyond it
  have haway : ∀ u ∈ Set.Icc (0 : ℝ) 1, (∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] u, t ∈ D ∧ OkStrict t (G t)) →
      ∃ δ > 0, ∀ b ∈ B, u + δ ≤ b ∨ b ≤ u - δ := by
    intro u _ h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    refine ⟨δ, hδ, fun b hb => ?_⟩
    by_contra hcon
    push Not at hcon
    refine hb.2 (hball ⟨?_, hb.1⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hcon.2], by linarith [hcon.1]⟩
  have hTpos : 0 < T := by
    obtain ⟨δ, hδ, h⟩ := haway 0 h01 (hopen 0 g₀ h0K hstrict0)
    refine hδ.trans_le (le_csInf hBne fun b hb => ?_)
    rcases h b hb with h1 | h1
    · linarith
    · linarith [hb.1.1]
  have hTD : T ∈ D := by
    have hDc : IsClosed D := (hKc.image continuous_fst).isClosed
    have h1 : Set.Ico (0 : ℝ) T ⊆ D := fun t ht => hbelow t ht.1 ht.2
    have h2 := closure_minimal h1 hDc
    rw [closure_Ico hTpos.ne] at h2
    exact h2 ⟨hT.1, le_rfl⟩
  refine hmain T hT (fun t ht => ?_) (Or.inr fun hst => ?_)
  · rcases ht.2.lt_or_eq with h | h
    · exact hbelow t ht.1 h
    · rw [h]
      exact hTD
  obtain ⟨δ, hδ, h⟩ := haway T hT (hopen T (G T) (hGK T hTD) hst)
  have h1 : T + δ ≤ sInf B := by
    refine le_csInf hBne fun b hb => ?_
    rcases h b hb with h1 | h1
    · exact h1
    · have : T ≤ b := csInf_le hBbdd hb
      linarith
  linarith

end QD.M1Path
