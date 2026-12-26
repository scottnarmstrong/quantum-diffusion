module

public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1Ward
public import QD.Lib.Walk
public import QD.Lib.UpperUnique
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Proof of Proposition 5.1 (The shifted resolvent)

Uniqueness and the invertibility of the Jacobian are the paper's strict contraction of `τ Y S` in a
weighted maximum norm (the shared lemmas are in `QD.Lib.Resolvent`). Existence is obtained by continuation in the coefficient of `S` (from `0` to `τ`), in place of the paper's use
of Brouwer's theorem: the set of coefficients with a solution `Im g ≥ 0` is closed by compactness and open by the inverse function
theorem, whose derivative is the Jacobian above. The limit from the upper half-plane is the paper's implicit function argument.
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate Topology
open Filter QD.Lib.Resolvent QD.Lib.UpperUnique

namespace QD.Stability

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

section Solutions

variable {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ}

omit [DecidableEq σ] in
/-- A priori bound `|g_x| ≤ 1/η`. -/
lemma norm_le_inv (hM : 0 < M) (hS : ∀ x y, 0 ≤ S x y) {s η : ℝ} (hs : s ≤ 1) (hη : 0 < η)
    {G : Matrix (σ × Fin M) (σ × Fin M) ℂ} {g : σ → ℂ} (h : WardData S s η G g) (hg : ∀ x, g x = siteTrace G x) (x : σ) :
    ‖g x‖ ≤ η⁻¹ := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : blockSq G x x * η ≤ ‖g x‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (g x)))
    rw [h.left x]
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hs) ?_))
      (blockSq_nonneg _ _ _)) (Finset.single_le_sum
      (f := fun y => blockSq G x y * (η + (1 - s) * (S *ᵥ fun y => (g y).im) y))
      (fun y _ => mul_nonneg (blockSq_nonneg _ _ _) ?_) (Finset.mem_univ x))
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (hS x z) (h.pos z).le
    · exact add_nonneg hη.le (mul_nonneg (sub_nonneg.2 hs)
        (Finset.sum_nonneg fun z _ => mul_nonneg (hS y z) (h.pos z).le))
  have h2 : ‖g x‖ ^ 2 ≤ blockSq G x x := by
    have h3 : ‖∑ a, G (x, a) (x, a)‖ ^ 2 ≤ (M : ℝ) * ∑ a, ‖G (x, a) (x, a)‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : Fin M => ‖G (x, a) (x, a)‖)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans this
    have h4 : ∑ a, ‖G (x, a) (x, a)‖ ^ 2 ≤ ∑ a, ∑ b, ‖G (x, a) (x, b)‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b => ‖G (x, a) (x, b)‖ ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    rw [hg x, siteTrace, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, blockSq]
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hMr.le)) (sq_nonneg _)).trans_eq ?_
    field_simp
  rcases eq_or_lt_of_le (norm_nonneg (g x)) with h0 | h0
  · rw [← h0]
    exact (inv_pos.2 hη).le
  rw [inv_eq_one_div, le_div_iff₀ hη]
  refine le_of_mul_le_mul_left ?_ h0
  rw [mul_one, ← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right h2 hη.le).trans h1

/-- The Jacobian is invertible at an upper solution. -/
lemma upper_jacobian (hS : ∀ x y, 0 ≤ S x y) (wd : WardFacts H' S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) {g : σ → ℂ} (hg : SolvesShifted H' S t z g) (him : ∀ x, 0 ≤ (g x).im) :
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g) * cplx S)) := by
  have h := wardData_upper hS wd ht0 ht1 hz hg him
  refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => sub_eq_zero.1 ?_
  have h0 := Matrix.mulVec_sub (1 - ((1 - t : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g) * cplx S)) a b
  rw [hab, sub_self, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h0
  exact eq_zero_of_contraction (τ := 1 - t) (sub_nonneg.2 ht1) hS _ _
    (fun x => Real.sqrt_pos.2 (mul_pos (h.pos x) (h.pos x))) (contraction_bound hS ht1 hz h h) _ h0

/-- Existence of the upper solution, by continuation in the coefficient of `S`. -/
lemma upper_exists (hM : 0 < M) (hH : H'.IsHermitian) (hS : ∀ x y, 0 ≤ S x y) (wd : WardFacts H' S) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (z : ℂ) (hz : 0 < z.im) :
    ∃ g : σ → ℂ, SolvesShifted H' S s z g ∧ ∀ x, 0 ≤ (g x).im := by
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.2 hs1
  have hτ1 : τ ≤ 1 := sub_le_self _ hs0
  let p : ℝ → ℂ × ℂ := fun t => (z, ((t * τ : ℝ) : ℂ))
  have harg : ∀ (t : ℝ) (g : σ → ℂ), shiftedArg H' S (1 - t * τ) z g = arg H' S (p t) g := by
    intro t g
    simp only [shiftedArg, arg, p, sub_sub_cancel]
  have hrange : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - t * τ ∧ 1 - t * τ ≤ 1 := fun t ht =>
    ⟨sub_nonneg.2 ((mul_le_mul ht.2 hτ1 hτ0 zero_le_one).trans_eq (one_mul 1)), sub_le_self _ (mul_nonneg ht.1 hτ0)⟩
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g : σ → ℂ, (∀ x, 0 ≤ (g x).im) → IsUnit (arg H' S (p t) g) :=
    fun t ht g hg => harg t g ▸ isUnit_arg hH _ z g (height_pos hS (hrange t ht).2 hz hg)
  set C : Set (ℝ × (σ → ℂ)) := Set.Icc (0 : ℝ) 1 ×ˢ
    (Metric.closedBall (0 : σ → ℂ) z.im⁻¹ ∩ {g | ∀ x, 0 ≤ (g x).im}) with hC
  have himcl : IsClosed {g : σ → ℂ | ∀ x, 0 ≤ (g x).im} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply x))
  have hCc : IsCompact C := isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right himcl)
  set F : ℝ × (σ → ℂ) → (σ → ℂ) := fun q => q.2 - traceMap H' S (p q.1) q.2 with hF
  have hFc : ContinuousOn F C := by
    intro q hq
    have h1 : ContinuousAt (fun q : (σ → ℂ) × (ℂ × ℂ) => traceMap H' S q.2 q.1) (q.2, p q.1) :=
      (contDiffAt_traceMap H' S (q.2, p q.1) (hunit q.1 hq.1 q.2 hq.2.2)).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × (σ → ℂ) => (q.2, p q.1)) q := by
      simp only [p]
      fun_prop
    exact (continuousAt_snd.sub (ContinuousAt.comp (x := q) (f := fun q : ℝ × (σ → ℂ) => (q.2, p q.1)) h1 h2)).continuousWithinAt
  have hZ : IsCompact (C ∩ F ⁻¹' {0}) :=
    hCc.of_isClosed_subset (hFc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_singleton) Set.inter_subset_left
  set A : Set ℝ := Prod.fst '' (C ∩ F ⁻¹' {0}) with hA
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g : σ → ℂ, SolvesShifted H' S (1 - t * τ) z g → (∀ x, 0 ≤ (g x).im) →
      t ∈ A := by
    intro t ht g hg him
    refine ⟨(t, g), ⟨⟨ht, ?_, him⟩, ?_⟩, rfl⟩
    · have h := wardData_upper hS wd (hrange t ht).1 (hrange t ht).2 hz hg him
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (inv_pos.2 hz).le]
      exact norm_le_inv hM hS (hrange t ht).2 hz h hg.2
    · change g - traceMap H' S (p t) g = 0
      refine sub_eq_zero.2 (funext fun x => ?_)
      rw [hg.2 x, shiftedResolvent, harg]
      rfl
  have hsolv : ∀ t ∈ A, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ g : σ → ℂ, SolvesShifted H' S (1 - t * τ) z g ∧ ∀ x, 0 ≤ (g x).im := by
    rintro t ⟨⟨t', g⟩, ⟨⟨ht, -, him⟩, heq⟩, rfl⟩
    have heq' : g = traceMap H' S (p t') g := sub_eq_zero.1 heq
    refine ⟨ht, g, ⟨harg t' g ▸ hunit t' ht g him, fun x => ?_⟩, him⟩
    rw [shiftedResolvent, harg]
    exact congrFun heq' x
  have h0A : (0 : ℝ) ∈ A := by
    have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    set g : σ → ℂ := traceMap H' S (p 0) 0 with hg
    have hind : ∀ g' : σ → ℂ, arg H' S (p 0) g' = arg H' S (p 0) 0 := by
      intro g'
      simp [arg, p]
    have hsol : SolvesShifted H' S (1 - 0 * τ) z g := by
      refine ⟨?_, fun x => ?_⟩
      · rw [harg, hind]
        exact hunit 0 h00 0 (fun _ => by simp)
      · rw [shiftedResolvent, harg, hind]
        rfl
    have hw : ∀ x, 0 < z.im + (1 - (1 - 0 * τ)) * (S *ᵥ fun y => (g y).im) x := by
      intro x
      simpa using hz
    exact hmem 0 h00 g hsol fun x => ((wd _ (hrange 0 h00).1 (hrange 0 h00).2 z hz.le g hsol hw).pos x).le
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((hZ.image continuous_fst).isClosed.inter isClosed_Icc) h0A fun t ht => ?_
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.2.1, ht.2.2.le⟩
    obtain ⟨-, g, hg, him⟩ := hsolv t ht.1
    have hr := hrange t htI
    have hpos := (wardData_upper hS wd hr.1 hr.2 hz hg him).pos
    have hAu : IsUnit (arg H' S (p t) g) := harg t g ▸ hg.1
    have htr : g = traceMap H' S (p t) g := funext fun x => by
      rw [hg.2 x, shiftedResolvent, harg]
      rfl
    have hJ := upper_jacobian hS wd hr.1 hr.2 hz hg him
    rw [sub_sub_cancel, shiftedResolvent, harg] at hJ
    obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_branch H' S (p t) g hAu htr hJ
    have hpc : ContinuousAt p t := by
      simp only [p]
      fun_prop
    have hev1 : ∀ᶠ u in 𝓝 t, IsUnit (arg H' S (p u) (ψ (p u))) ∧ ψ (p u) = traceMap H' S (p u) (ψ (p u)) :=
      hpc.tendsto.eventually hψ
    have hev2 : ∀ᶠ u in 𝓝 t, ∀ x, 0 < (ψ (p u) x).im := by
      refine eventually_all.2 fun x => ?_
      have h1 : ContinuousAt (fun u => (ψ (p u) x).im) t :=
        Complex.continuous_im.continuousAt.comp ((continuous_apply x).continuousAt.comp (hψc.comp hpc))
      have h0 : 0 < (ψ (p t) x).im := by rw [hψ0]; exact hpos x
      exact h1.eventually (lt_mem_nhds h0)
    have hIcc : ∀ᶠ u in 𝓝[>] t, u ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2.2)] with u hu hu1
      exact ⟨ht.2.1.trans (le_of_lt hu), hu1.le⟩
    filter_upwards [hIcc, nhdsWithin_le_nhds (hev1.and hev2)] with u hu h
    refine hmem u hu (ψ (p u)) ⟨harg u _ ▸ h.1.1, fun x => ?_⟩ fun x => (h.2 x).le
    rw [shiftedResolvent, harg]
    exact congrFun h.1.2 x
  obtain ⟨-, g, hg, him⟩ := hsolv 1 (hsub ⟨zero_le_one, le_rfl⟩)
  rw [one_mul] at hg
  exact ⟨g, by simpa only [hτ, sub_sub_cancel] using hg, him⟩

/-- At a real energy: a positive branch has `Im g > 0` and is the limit of the upper solutions. -/
lemma branch_limit (hS : ∀ x y, 0 ≤ S x y) (wd : WardFacts H' S) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 < 1 - s) (E : ℝ) (g : σ → ℂ) (hg : IsPositiveBranch H' S s E g) :
    (∀ x, 0 < (g x).im) ∧ ∀ gU : ℝ → σ → ℂ, (∀ η : ℝ, 0 < η → IsUpperSolution H' S s ⟨E, η⟩ (gU η)) →
      Tendsto gU (𝓝[>] 0) (𝓝 g) ∧
        Tendsto (fun η : ℝ => shiftedResolvent H' S s ⟨E, η⟩ (gU η)) (𝓝[>] 0)
          (𝓝 (shiftedResolvent H' S s (E : ℂ) g)) := by
      obtain ⟨-, hsol, hSpos, hJ⟩ := hg
      have hw : ∀ x, 0 < (E : ℂ).im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
        intro x
        rw [Complex.ofReal_im, zero_add]
        exact mul_pos hτ (hSpos x)
      refine ⟨(wd s hs0 hs1 E (by simp) g hsol hw).pos, fun gU hgU => ?_⟩
      set p₀ : ℂ × ℂ := ((E : ℂ), ((1 - s : ℝ) : ℂ)) with hp₀
      have harg : ∀ (z : ℂ) (g : σ → ℂ), shiftedArg H' S s z g = arg H' S (z, ((1 - s : ℝ) : ℂ)) g := fun _ _ => rfl
      have hAu : IsUnit (arg H' S p₀ g) := hsol.1
      have htr : g = traceMap H' S p₀ g := funext hsol.2
      obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_branch H' S p₀ g hAu htr hJ
      set z : ℝ → ℂ := fun η => ⟨E, η⟩ with hzdef
      have hzc : Continuous z := by
        have : z = fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I := by
          funext η
          apply Complex.ext <;> simp [z]
        rw [this]
        fun_prop
      have hz0 : z 0 = (E : ℂ) := by
        apply Complex.ext <;> simp [z]
      set p : ℝ → ℂ × ℂ := fun η => (z η, ((1 - s : ℝ) : ℂ)) with hpdef
      have hpc : Continuous p := hzc.prodMk continuous_const
      have hp0 : p 0 = p₀ := by simp only [p, hz0, p₀]
      have hψp : Tendsto (fun η => ψ (p η)) (𝓝 0) (𝓝 g) := by
        have h1 : Tendsto p (𝓝 0) (𝓝 p₀) := hp0 ▸ hpc.tendsto 0
        exact hψ0 ▸ hψc.tendsto.comp h1
      have hev1 : ∀ᶠ η in 𝓝 (0 : ℝ), IsUnit (arg H' S (p η) (ψ (p η))) ∧
          ψ (p η) = traceMap H' S (p η) (ψ (p η)) := (hp0 ▸ hpc.tendsto 0 : Tendsto p (𝓝 0) (𝓝 p₀)).eventually hψ
      have hev2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x, 0 < (1 - s) * (S *ᵥ fun y => (ψ (p η) y).im) x := by
        refine eventually_all.2 fun x => ?_
        have hc : Continuous fun v : σ → ℂ => (1 - s) * (S *ᵥ fun y => (v y).im) x := by
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        exact ((hc.tendsto g).comp hψp).eventually (lt_mem_nhds (mul_pos hτ (hSpos x)))
      have heq : ∀ᶠ η in 𝓝[>] (0 : ℝ), ψ (p η) = gU η := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hev1.and hev2)] with η hη h
        have hη' : 0 < η := hη
        have hsolψ : SolvesShifted H' S s (z η) (ψ (p η)) := ⟨h.1.1, fun x => congrFun h.1.2 x⟩
        have hwψ : ∀ x, 0 < (z η).im + (1 - s) * (S *ᵥ fun y => (ψ (p η) y).im) x := fun x =>
          add_pos hη' (h.2 x)
        have him := (wd s hs0 hs1 (z η) hη'.le _ hsolψ hwψ).pos
        have hU := hgU η hη'
        exact upper_unique hS wd hs0 hs1 hη' hsolψ (fun x => (him x).le) hU.2.1 hU.2.2
      have hlim : Tendsto gU (𝓝[>] 0) (𝓝 g) := (hψp.mono_left nhdsWithin_le_nhds).congr' heq
      refine ⟨hlim, ?_⟩
      have hcont : ContinuousAt (fun q : (σ → ℂ) × (ℂ × ℂ) => (arg H' S q.2 q.1)⁻¹) (g, p₀) := by
        have h1 : ContinuousAt Inv.inv (arg H' S p₀ g) := by
          refine continuousAt_matrix_inv _ ?_
          obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 hAu
          rw [← hu]
          exact NormedRing.inverse_continuousAt u
        exact ContinuousAt.comp (x := (g, p₀)) (f := fun q : (σ → ℂ) × (ℂ × ℂ) => arg H' S q.2 q.1) h1
          (continuous_arg H' S).continuousAt
      have hpair : Tendsto (fun η => (gU η, p η)) (𝓝[>] 0) (𝓝 (g, p₀)) :=
        hlim.prodMk_nhds (hp0 ▸ (hpc.tendsto 0).mono_left nhdsWithin_le_nhds)
      have h1 : (fun η : ℝ => shiftedResolvent H' S s ⟨E, η⟩ (gU η)) =
          (fun q : (σ → ℂ) × (ℂ × ℂ) => (arg H' S q.2 q.1)⁻¹) ∘ fun η => (gU η, p η) := rfl
      have h2 : shiftedResolvent H' S s (E : ℂ) g = (fun q : (σ → ℂ) × (ℂ × ℂ) => (arg H' S q.2 q.1)⁻¹) (g, p₀) := rfl
      rw [h1, h2]
      exact Tendsto.comp hcont hpair

end Solutions

theorem proof : QD.M1Ward.Stmt → QD.Stability.Stmt := by
  intro ward cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 S τ
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg
  have : NeZero M := ⟨hM.ne'⟩
  -- the Ward lemma
  have wd : WardFacts H' S := by
    intro t ht0 ht1 z hz g hg hw
    obtain ⟨-, -, hpd, hl, hr⟩ := ward cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH t ht0 ht1 z hz g hg hw
    set G := shiftedResolvent H' S t z g with hG
    have hdiag : ∀ (x : Λ) (a : Fin M), 0 < (G (x, a) (x, a)).im := by
      intro x a
      have h := hpd.diag_pos (i := (x, a))
      have e : matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) := by
        rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.im_eq_sub_conj,
          smul_eq_mul, Complex.star_def]
        ring
      rw [e] at h
      exact Complex.zero_lt_real.1 h
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · have hgx : (g x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
        rw [hg.2 x, siteTrace, ← hG, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
          Complex.im_sum]
      rw [hgx]
      exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hM))
        (Finset.sum_pos (fun a _ => hdiag x a) Finset.univ_nonempty)
    · refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hM)) (Finset.sum_pos (fun a _ => ?_) Finset.univ_nonempty)
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 fun h => ?_) 2⟩
      have := hdiag x a
      rw [h] at this
      exact lt_irrefl _ this
    · have h := hl x
      simp only [twoRes_conjTranspose, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj] at h
      exact h
    · have h := hr x
      simp only [twoRes_conjTranspose, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj] at h
      exact h
  have hup : ∀ z : ℂ, 0 < z.im → ∃! g : Λ → ℂ, IsUpperSolution H' S s z g := by
    intro z hz
    obtain ⟨g, hg, him⟩ := upper_exists hM hH hS wd hs0 hs1 z hz
    exact ⟨g, ⟨hz, hg, him⟩, fun g' h' => upper_unique hS wd hs0 hs1 hz h'.2.1 h'.2.2 hg him⟩
  refine ⟨hup, fun z g hg => ?_, fun hτ E g hg => ?_⟩
  · obtain ⟨hz, hsol, him⟩ := hg
    intro G
    have h := wardData_upper hS wd hs0 hs1 hz hsol him
    refine ⟨fun x => ?_, h.pos, upper_jacobian hS wd hs0 hs1 hz hsol him⟩
    have hw := (ward cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 z hz.le g hsol (height_pos hS hs1 hz him)).2.2.2.1 x
    have hcast : ∀ y, (cplx S *ᵥ fun y' => (((g y').im : ℝ) : ℂ)) y = (((S *ᵥ fun y' => (g y').im) y : ℝ) : ℂ) := by
      intro y
      simp [cplx, Matrix.mulVec, dotProduct]
    refine hw.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [hcast]
    simp only [G, S, τ]
    push_cast
    rfl
  · have hreal := branch_limit hS wd hs0 hs1 hτ E
    obtain ⟨hpos, hlim⟩ := hreal g hg
    refine ⟨fun g' hg' => ?_, hpos, hlim⟩
    choose gU hgU using fun η : {η : ℝ // 0 < η} => (hup ⟨E, η.1⟩ η.2).exists
    set gU' : ℝ → Λ → ℂ := fun η => if h : 0 < η then gU ⟨η, h⟩ else 0 with hgU'
    have hfam : ∀ η : ℝ, 0 < η → IsUpperSolution H' S s ⟨E, η⟩ (gU' η) := fun η hη => by
      simp only [gU', dite_eq_left hη]
      exact hgU ⟨η, hη⟩
    exact tendsto_nhds_unique ((hreal g' hg').2 gU' hfam).1 (hlim gU' hfam).1

end QD.Stability
