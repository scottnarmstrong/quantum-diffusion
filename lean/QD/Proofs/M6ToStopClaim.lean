module

public import QD.Proofs.M6ToStopClaim.Estimates
public import QD.Proofs.M6ToStopClaim.Start
public import QD.Statements.M1.Stability
public import QD.Statements.Background.BrownianRightCont

/-!
# The solution and the Ward bounds up to the stopping time (`M6ToStopClaim`, §10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
open Finset
open QD.Lib.BranchSolves

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Continuation -/

private lemma continuousOn_of_graph {Y : Type*} [TopologicalSpace Y] {K : Set (ℝ × Y)}
    (hK : IsCompact K) {s : Set ℝ} {f : ℝ → Y} (h1 : ∀ t ∈ s, (t, f t) ∈ K)
    (h2 : ∀ p ∈ K, p.1 ∈ s ∧ p.2 = f p.1) : ContinuousOn f s := by
  refine continuousOn_iff_isClosed.2 fun F hF =>
    ⟨Prod.fst '' (K ∩ Set.univ ×ˢ F), ?_, ?_⟩
  · exact ((hK.inter_right (isClosed_univ.prod hF)).image continuous_fst).isClosed
  · ext t
    constructor
    · rintro ⟨ht, hs⟩
      exact ⟨⟨(t, f t), ⟨h1 t hs, trivial, ht⟩, rfl⟩, hs⟩
    · rintro ⟨⟨p, ⟨hp, -, hpF⟩, rfl⟩, hs⟩
      refine ⟨?_, hs⟩
      change f p.1 ∈ F
      rw [← (h2 p hp).2]
      exact hpF

private lemma continuousOn_resolvent {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n]
    [DecidableEq n] {A : X → Matrix n n ℂ} {s : Set X} (hA : ContinuousOn A s)
    (hu : ∀ x ∈ s, IsUnit (A x)) : ContinuousOn (fun x => (A x)⁻¹) s := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine ContinuousOn.smul (ContinuousOn.inv₀ (f := fun x => (A x).det) ?_ fun x hx => ?_)
    (?_ : ContinuousOn (fun x => (A x).adjugate) s)
  · have h1 : Continuous fun B : Matrix n n ℂ => B.det :=
      Continuous.matrix_det (A := fun B : Matrix n n ℂ => B) continuous_id
    exact h1.comp_continuousOn hA
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (hu x hx)).ne_zero
  · have h1 : Continuous fun B : Matrix n n ℂ => B.adjugate :=
      Continuous.matrix_adjugate (A := fun B : Matrix n n ℂ => B) continuous_id
    exact h1.comp_continuousOn hA

private lemma continuation_path (hprof : QD.M6Profiles.Stmt) (hstab : QD.Stability.Stmt) :
    ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A → ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let Branch : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ → (Λ → ℂ) → Prop := fun H' s g =>
      if 0 < η then IsUpperSolution H' S s z g else IsPositiveBranch H' S s E g
    (Branch 0 0 (fun _ => m) ∧ shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η z m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m)) ∧
    ∀ (Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ 1 → (η = 0 → s₁ < 1) →
      heightLength (1 - s₁) η ≤ min ((M : ℝ) ^ b) (A * n) →
      ContinuousOn Hp (Set.Icc 0 s₁) → Hp 0 = 0 → (∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t)) →
      (∀ t, 0 ≤ t → t < s₁ → ∃ g, Branch (Hp t) t g ∧ M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m (Hp t) g) →
      ∃ gp : ℝ → Λ → ℂ, ContinuousOn gp (Set.Icc 0 s₁) ∧ ∀ t ∈ Set.Icc 0 s₁, Branch (Hp t) t (gp t) := by
  intro a b' ha hab hb cstar hc0 hc1 A _ Cpr hC CH Cpos Cmom Cop hCH hpos hmom hop q hq bb _
  set κ : ℝ := √((4 - (max |a| |b'|) ^ 2) / 64) with hκd
  obtain ⟨hκ0, hκ1, -⟩ := root_facts ha hab hb hκd le_rfl hab le_rfl zero_le_one
  obtain ⟨hρ0, hρ1, -, -⟩ := rho_facts hκ0 hκ1
  obtain ⟨E₀, hE₀, hexp⟩ := exp_sum_bound hρ0.le hρ1 (q + 1)
  obtain ⟨Cf, Cv, hCf, hCv, hP⟩ := profile_data hprof hC hq
  obtain ⟨M₀, hM₀⟩ := threshold (q := q) hκ0 hκ1 hE₀ hCf hCv
  refine ⟨M₀, ?_⟩
  intro M hM n _ Λ hΛ cd hcd hdeg E haE hEb η hη S z m Branch
  obtain ⟨hMpos, hε1, hε2⟩ := hM₀ M hM
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | ⟨h0, -⟩
    · exact h0.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | ⟨-, h0⟩
    · linarith
    · exact h0
  obtain ⟨-, -, hroot, hm1, hmim, hmu⟩ := root_facts ha hab hb hκd haE hEb hη0 hη1
  have hroot' : m * m + z * m + 1 = 0 := hroot
  have hm1' : ‖m‖ ≤ 1 := hm1
  have hmim' : κ ≤ m.im := hmim
  have hmu' : η = 0 → ‖m‖ = 1 := hmu
  obtain ⟨B, hS⟩ := walkData hc0 hcd hdeg Λ
  have hstart := start (M := M) (Cpr := Cpr) (q := q) (CH := CH) (Cpos := Cpos) (Cmom := Cmom)
    (Cop := Cop) (η := η) (E := E) (z := z) (m := m) hS hMpos hC hq hCH hpos hmom hop hη0 rfl hκ0
    hκ1 hroot' hm1' hmim' hmu'
  refine ⟨hstart, fun Hp s₁ hs0 hs1 hs1' _ hcont hHp0 hHp hgood => ?_⟩
  have hlt : ∀ t ∈ Set.Icc 0 s₁, η = 0 → t < 1 := fun t ht h => ht.2.trans_lt (hs1' h)
  rcases isEmpty_or_nonempty Λ with hemp | hne
  · refine ⟨fun _ _ => 0, continuousOn_const, fun t ht => ?_⟩
    have hsol : ∀ w : ℂ, SolvesShifted (Hp t) S t w (fun _ => 0) := fun w =>
      ⟨isUnit_of_subsingleton _, fun x => (IsEmpty.false x).elim⟩
    change if 0 < η then _ else _
    split_ifs with h
    · exact ⟨h, hsol _, fun x => (IsEmpty.false x).elim⟩
    · exact ⟨hlt t ht (le_antisymm (not_lt.1 h) hη0), hsol _, fun x => (IsEmpty.false x).elim,
        isUnit_of_subsingleton _⟩
  have hbox : IsBox Λ := by
    obtain ⟨o, ho⟩ := hΛ
    obtain ⟨⟨x, hx⟩⟩ := hne
    rw [ho] at hx
    have hx' := Finset.mem_Icc.1 hx
    exact ⟨_, _, hx'.1.trans hx'.2, ho⟩
  have hStab : ∀ t ∈ Set.Icc 0 s₁, _ := fun t ht =>
    hstab cstar hc0 hc1 Λ hbox cd hcd hdeg M hMpos (Hp t) (hHp t).1 t ht.1 (ht.2.trans hs1)
  have huniq : ∀ t ∈ Set.Icc 0 s₁, ∀ g g' : Λ → ℂ, Branch (Hp t) t g → Branch (Hp t) t g' →
      g' = g := by
    intro t ht g g' h h'
    obtain ⟨hU, -, hPos⟩ := hStab t ht
    by_cases h0 : 0 < η
    · simp only [Branch, ite_eq_left h0] at h h'
      exact (hU z h0).unique h' h
    · simp only [Branch, ite_eq_right h0] at h h'
      have := hlt t ht (le_antisymm (not_lt.1 h0) hη0)
      exact (hPos (by linarith) E g h).1 g' h'
  have key : ∃ K : Set (ℝ × (Λ → ℂ)), IsCompact K ∧ (∀ t ∈ Set.Icc 0 s₁, ∃ g, (t, g) ∈ K) ∧
      ∀ p ∈ K, p.1 ∈ Set.Icc 0 s₁ ∧ Branch (Hp p.1) p.1 p.2 := by
    set Hc : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t => Hp (max 0 (min t s₁)) with hHc
    have hHcc : Continuous Hc := by
      refine hcont.comp_continuous (by fun_prop) fun t => ?_
      exact ⟨le_max_left _ _, max_le hs0 (min_le_right _ _)⟩
    have hHce : ∀ t ∈ Set.Icc 0 s₁, Hc t = Hp t := fun t ht => by
      simp only [hHc]
      rw [min_eq_left ht.2, max_eq_right ht.1]
    set Ar : ℝ × (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun p => shiftedArg (Hc p.1) S p.1 z p.2 with hAr
    have hArc : Continuous Ar := by
      refine continuous_matrix fun i j => ?_
      have hg : Continuous fun p : ℝ × (Λ → ℂ) => (cplx S *ᵥ p.2) i.1 :=
        (continuous_apply i.1).comp (Continuous.matrix_mulVec continuous_const continuous_snd)
      have hH : Continuous fun p : ℝ × (Λ → ℂ) => Hc p.1 i j :=
        (continuous_apply_apply i j).comp (hHcc.comp continuous_fst)
      simp only [hAr, shiftedArg, orbDiag, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      refine (hH.sub continuous_const).sub
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul ?_)
      split_ifs
      exacts [hg, continuous_const]
    have htrace : ∀ (K0 : Set (ℝ × (Λ → ℂ))), (∀ p ∈ K0, IsUnit (Ar p)) →
        ContinuousOn (fun p => fun x => p.2 x - siteTrace ((Ar p)⁻¹) x) K0 := by
      intro K0 hu
      have hG := continuousOn_resolvent hArc.continuousOn hu
      refine continuousOn_pi.2 fun x => ?_
      refine ((continuous_apply x).comp continuous_snd).continuousOn.sub ?_
      unfold siteTrace
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ => ?_)
      exact ((continuous_apply_apply (x, a) (x, a)).comp_continuousOn hG)
    by_cases h0 : 0 < η
    · set K0 : Set (ℝ × (Λ → ℂ)) := Set.Icc 0 s₁ ×ˢ
        (Metric.closedBall 0 η⁻¹ ∩ {g | ∀ x, 0 ≤ (g x).im}) with hK0
      have hK0c : IsCompact K0 := by
        refine isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right ?_)
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x =>
          isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply x))
      have hfl : ∀ (t : ℝ) (g : Λ → ℂ), t ∈ Set.Icc 0 s₁ → (∀ x, 0 ≤ (g x).im) →
          ∀ x, η ≤ z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x := by
        intro t g ht hg x
        have h1 : 0 ≤ (S *ᵥ fun y => (g y).im) x :=
          sum_nonneg fun y _ => mul_nonneg (hS.nonneg x y) (hg y)
        have h2 : 0 ≤ 1 - t := by linarith [ht.2.trans hs1]
        exact le_add_of_nonneg_right (mul_nonneg h2 h1)
      have hu : ∀ p ∈ K0, IsUnit (Ar p) := fun p hp =>
        (resolvent_floor (Hc p.1) (by rw [hHce _ hp.1]; exact (hHp _).1) S p.1 z p.2 h0
          (hfl _ _ hp.1 hp.2.2)).1
      set K := K0 ∩ (fun p => fun x => p.2 x - siteTrace ((Ar p)⁻¹) x) ⁻¹' {0} with hK
      have hKc : IsCompact K :=
        hK0c.of_isClosed_subset ((htrace K0 hu).preimage_isClosed_of_isClosed hK0c.isClosed
          isClosed_singleton) Set.inter_subset_left
      refine ⟨K, hKc, fun t ht => ?_, fun p hp => ?_⟩
      · obtain ⟨g, hg, -⟩ := (hStab t ht).1 z h0
        have hG := (resolvent_floor (Hp t) (hHp t).1 S t z g h0 (hfl t g ht hg.2.2)).2.2.2
        have htr : ∀ x, g x = siteTrace (shiftedResolvent (Hp t) S t z g) x := hg.2.1.2
        refine ⟨g, ⟨ht, ?_, hg.2.2⟩, ?_⟩
        · rw [mem_closedBall_zero_iff]
          refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hη0)).2 fun x => ?_
          change ‖g x‖ ≤ η⁻¹
          rw [htr x]
          exact (norm_siteTrace_le hMpos _ x).trans hG
        · rw [Set.mem_preimage, Set.mem_singleton_iff]
          funext x
          simp only [hAr, hHce t ht, Pi.zero_apply]
          exact sub_eq_zero.2 (htr x)
      · obtain ⟨hp0, hp1⟩ := hp
        refine ⟨hp0.1, ?_⟩
        have hun := hu p hp0
        simp only [hAr, hHce _ hp0.1] at hun
        simp only [Branch, ite_eq_left h0]
        refine ⟨h0, ⟨hun, fun x => ?_⟩, hp0.2.2⟩
        have := congrFun (Set.mem_singleton_iff.1 hp1) x
        simp only [hAr, hHce _ hp0.1, Pi.zero_apply] at this
        exact sub_eq_zero.1 this
    · have hη00 : η = 0 := le_antisymm (not_lt.1 h0) hη0
      have hs11 : s₁ < 1 := hs1' hη00
      set ε : ℝ := (M : ℝ) ^ (-0.49 : ℝ) with hεd
      have hε0 : 0 ≤ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
      set K0 : Set (ℝ × (Λ → ℂ)) := Set.Icc 0 s₁ ×ˢ
        (Metric.closedBall 0 (1 + κ) ∩ {g | ∀ x, κ / 2 ≤ (g x).im}) with hK0
      have hK0c : IsCompact K0 := by
        refine isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right ?_)
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x =>
          isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply x))
      have hv : ∀ (g : Λ → ℂ), (∀ x, κ / 2 ≤ (g x).im) → ∀ x,
          κ / 2 ≤ (S *ᵥ fun y => (g y).im) x := by
        intro g hg x
        have e : κ / 2 = ∑ y, S x y * (κ / 2) := by rw [← sum_mul, hS.row, one_mul]
        rw [e]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (hS.nonneg x y)
      have hu : ∀ p ∈ K0, IsUnit (Ar p) := by
        intro p hp
        have hτ : 0 < 1 - p.1 := by linarith [hp.1.2]
        refine (resolvent_floor (Hc p.1) (by rw [hHce _ hp.1]; exact (hHp _).1) S p.1 z p.2
          (mul_pos hτ (half_pos hκ0)) fun x => ?_).1
        have := mul_le_mul_of_nonneg_left (hv p.2 hp.2.2 x) hτ.le
        exact this.trans (le_add_of_nonneg_left hη0)
      set F : ℝ × (Λ → ℂ) → Λ → Λ → ℝ := fun p x y =>
        ‖(twoRes ((Ar p)⁻¹) ((Ar p)⁻¹) - walkKernel S p.1 m m) x y‖
          - ε * prof Cpr q (heightLength (1 - p.1) η) x y with hF
      have hFc : ContinuousOn F K0 := by
        have hG := continuousOn_resolvent hArc.continuousOn hu
        have hGe : ∀ i j, ContinuousOn (fun p => (Ar p)⁻¹ i j) K0 := fun i j =>
          (continuous_apply_apply i j).comp_continuousOn hG
        have hm0 : m ≠ 0 := fun h => by
          rw [h, Complex.zero_im] at hmim'
          linarith
        have hW : ContinuousOn (fun p : ℝ × (Λ → ℂ) => walkKernel S p.1 m m) K0 := by
          unfold walkKernel
          refine continuousOn_resolvent (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
          have hs01 : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.1, hp.1.2.trans hs1⟩
          obtain ⟨J, hJ, -⟩ := jacobian_ref hS hκ0 hκ1 hm1' hmim' hs01.1 hs01.2
          have e : walkLambda m m • (1 : Matrix Λ Λ ℂ) - (p.1 : ℂ) • cplx S
              = (m * m)⁻¹ • (1 - ((p.1 : ℂ) * (m * m)) • cplx S) := by
            unfold walkLambda
            rw [smul_sub, smul_smul]
            congr 2
            field_simp
          have han : ‖(p.1 : ℂ) * (m * m)‖ ≤ 1 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs01.1]
            refine (mul_le_of_le_one_left (by positivity) hs01.2).trans ?_
            exact (mul_le_of_le_one_left (norm_nonneg _) hm1').trans hm1'
          have hare : ((p.1 : ℂ) * (m * m)).re ≤ 1 - 2 * κ ^ 2 := by
            have h1 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm1'
            rw [Complex.sq_norm, Complex.normSq_apply] at h1
            have h2 : κ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hκ0.le hmim' 2
            have h3 : (m * m).re ≤ 1 - 2 * κ ^ 2 := by
              rw [Complex.mul_re]
              nlinarith only [h1, h2]
            rw [Complex.re_ofReal_mul]
            rcases le_total 0 (m * m).re with h | h
            · exact (mul_le_of_le_one_left h hs01.2).trans h3
            · exact (mul_nonpos_of_nonneg_of_nonpos hs01.1 h).trans (by nlinarith only [hκ1])
          rw [e]
          exact (ref_inverse hS.repr hS.Bnorm hS.Brange han hare hκ0 hκ1).1.smul
            (Units.mk0 _ (inv_ne_zero (mul_ne_zero hm0 hm0)))
        refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => ?_
        refine ContinuousOn.sub (ContinuousOn.norm ?_) (continuousOn_const.mul ?_)
        · simp only [Matrix.sub_apply]
          refine ContinuousOn.sub ?_ ((continuous_apply_apply x y).comp_continuousOn hW)
          unfold twoRes
          refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
            continuousOn_finsetSum _ fun b _ => ?_)
          exact (hGe _ _).mul (hGe _ _)
        · have hh : ContinuousOn (fun p : ℝ × (Λ → ℂ) => heightLength (1 - p.1) η) K0 := by
            unfold heightLength
            refine ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun p hp =>
              Or.inl ?_
            have : 0 < 1 - p.1 + η := by linarith [hp.1.2]
            exact this.ne'
          have hh0 : ∀ p ∈ K0, 0 < heightLength (1 - p.1) η := fun p hp =>
            Real.rpow_pos_of_pos (by linarith [hp.1.2]) _
          have hCq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
          unfold prof M6.sqProfile
          refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun p hp => Or.inl ?_)
          · refine continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul hh)
              fun p hp => (mul_pos hCq (hh0 p hp)).ne')
          · have : 0 ≤ (supDist x.1 y.1 : ℝ) / (Cpr * q * heightLength (1 - p.1) η) :=
              div_nonneg (Nat.cast_nonneg _) (mul_pos hCq (hh0 p hp)).le
            positivity
      set K1 := K0 ∩ (fun p => fun x => p.2 x - siteTrace ((Ar p)⁻¹) x) ⁻¹' {0} with hK1
      set K := K1 ∩ F ⁻¹' {w | ∀ x y, w x y ≤ 0} with hK
      have hK1c : IsCompact K1 :=
        hK0c.of_isClosed_subset ((htrace K0 hu).preimage_isClosed_of_isClosed hK0c.isClosed
          isClosed_singleton) Set.inter_subset_left
      have hcl : IsClosed {w : Λ → Λ → ℝ | ∀ x y, w x y ≤ 0} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le ((continuous_apply y).comp (continuous_apply x)) continuous_const
      have hKc : IsCompact K :=
        hK1c.of_isClosed_subset ((hFc.mono Set.inter_subset_left).preimage_isClosed_of_isClosed
          hK1c.isClosed hcl) Set.inter_subset_left
      have hmem : ∀ t ∈ Set.Icc 0 s₁, ∀ g : Λ → ℂ, SolvesShifted (Hp t) S t z g →
          (∀ x, ‖g x - m‖ ≤ ε) →
          (∀ x y, ‖(twoRes (shiftedResolvent (Hp t) S t z g) (shiftedResolvent (Hp t) S t z g)
            - walkKernel S t m m) x y‖ ≤ ε * prof Cpr q (heightLength (1 - t) η) x y) →
          (t, g) ∈ K := by
        intro t ht g hsol hg hX
        have hgm : ∀ x, κ / 2 ≤ (g x).im ∧ ‖g x‖ ≤ 1 + κ := by
          intro x
          have h1 := (Complex.abs_im_le_norm (g x - m)).trans ((hg x).trans hε1)
          rw [Complex.sub_im, abs_le] at h1
          refine ⟨by linarith only [h1.1, hmim'], ?_⟩
          have h2 := norm_le_norm_add_norm_sub' (g x) m
          have h3 := (hg x).trans hε1
          linarith only [h2, h3, hm1', hκ0]
        refine ⟨⟨⟨ht, ?_, fun x => (hgm x).1⟩, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff]
          exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hgm x).2
        · rw [Set.mem_preimage, Set.mem_singleton_iff]
          funext x
          simp only [hAr, hHce t ht, Pi.zero_apply]
          exact sub_eq_zero.2 (hsol.2 x)
        · intro x y
          simp only [hF, hAr, hHce t ht]
          exact sub_nonpos.2 (hX x y)
      have hsub : ∀ t, 0 ≤ t → t < s₁ → t ∈ Prod.fst '' K := by
        intro t ht0 ht1
        obtain ⟨g, hbr, hstop⟩ := hgood t ht0 ht1
        obtain ⟨-, -, -, hg, hX, -⟩ := hstop
        exact ⟨(t, g), hmem t ⟨ht0, ht1.le⟩ g (solves_of_branch hη0 hbr) hg hX, rfl⟩
      have h00 : (0 : ℝ) ∈ Prod.fst '' K := by
        have ht : (0 : ℝ) ∈ Set.Icc 0 s₁ := ⟨le_rfl, hs0⟩
        obtain ⟨hbr, -, hstop⟩ := hstart
        obtain ⟨-, -, -, hg, hX, -⟩ := hstop
        refine ⟨(0, fun _ => m), hmem 0 ht _ ?_ hg ?_, rfl⟩
        · rw [hHp0]
          exact solves_of_branch hη0 hbr
        · rw [hHp0]
          exact hX
      have hcov : Set.Icc 0 s₁ ⊆ Prod.fst '' K := by
        rcases hs0.eq_or_lt with h | h
        · rw [← h, Set.Icc_self, Set.singleton_subset_iff]
          exact h00
        · rw [← closure_Ico h.ne]
          exact closure_minimal (fun t ht => hsub t ht.1 ht.2)
            (hKc.image continuous_fst).isClosed
      refine ⟨K, hKc, fun t ht => ?_, fun p hp => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := hcov ht
        exact ⟨p.2, hp⟩
      · obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
        refine ⟨hp0.1, ?_⟩
        have hun := hu p hp0
        simp only [hAr, hHce _ hp0.1] at hun
        have ht1 : p.1 < 1 := hp0.1.2.trans_lt hs11
        have hsol : SolvesShifted (Hp p.1) S p.1 z p.2 := by
          refine ⟨hun, fun x => ?_⟩
          have := congrFun (Set.mem_singleton_iff.1 hp1) x
          simp only [hAr, hHce _ hp0.1, Pi.zero_apply] at this
          exact sub_eq_zero.1 this
        have e : (E : ℂ) = z := by
          change (E : ℂ) = ⟨E, η⟩
          rw [hη00]
          rfl
        have hX : ∀ x y, ‖(twoRes (shiftedResolvent (Hp p.1) S p.1 z p.2)
            (shiftedResolvent (Hp p.1) S p.1 z p.2) - walkKernel S p.1 m m) x y‖
            ≤ ε * prof Cpr q (heightLength (1 - p.1) η) x y := by
          intro x y
          have := hp2 x y
          simp only [hF, hAr, hHce _ hp0.1] at this
          exact sub_nonpos.1 this
        obtain ⟨j1, -, -⟩ := jacobian (Cpr := Cpr) (q := q) (η := η) (ε := ε) hS hκ0 hκ1 hm1' hmim'
          hp0.1.1 ht1.le hη0 hη1 (by linarith) hC hq hε0 hE₀ hexp hCf.le hCv.le (hP Λ) hε2 _ hX
        simp only [Branch, ite_eq_right h0]
        refine ⟨ht1, e ▸ hsol, fun x => (half_pos hκ0).trans_le (hv p.2 hp0.2.2 x), ?_⟩
        rw [e]
        exact j1
  obtain ⟨K, hKc, hfib, hbr⟩ := key
  choose! gp hgp using hfib
  refine ⟨gp, continuousOn_of_graph hKc hgp fun p hp => ⟨(hbr p hp).1, ?_⟩,
    fun t ht => (hbr _ (hgp t ht)).2⟩
  exact huniq p.1 (hbr p hp).1 _ _ (hbr _ (hgp p.1 (hbr p hp).1)).2 (hbr p hp).2

theorem proof : QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.BrownianRightCont.Stmt →
    QD.M6ToStopClaim.Stmt :=
  fun hprof hstab _ => ⟨estimates hprof, continuation_path hprof hstab⟩

end QD.M6ToStopClaim
