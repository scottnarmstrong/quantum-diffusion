module

public import QD.Defs.M2.Ito
public import QD.Defs.M4.Setting
public import QD.Lib.BlockNorm
public import QD.Lib.SiteTrace
public import QD.Proofs.Paramchange.Perturb
public import QD.Proofs.Paramchange.Ward
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Proposition 12.1: the change of one parameter

The fixed point of `b ↦ b + 𝓘 (⟨G(b)⟩ - g - b)` on the ball `‖b‖_∞ ≤ h^{-7}`, with `G(b)` the resolvent at the new parameter
and the trial field `g + b`. The contraction is proved as a Lipschitz bound, from the resolvent identity between two trial
resolvents. The argument works directly at a real old parameter: the weight of the Ward identity is at least `τ / K` there too.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Paramchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A gain of half a power of `h ≥ 10^4` absorbs a constant at most `100`. -/
lemma const_mul_rpow_le {h c a b : ℝ} (hh : 10 ^ 4 ≤ h) (hc : c ≤ 100) (hab : a + 1 / 2 ≤ b) :
    c * h ^ a ≤ h ^ b := by
  have h0 : (0 : ℝ) < h := lt_of_lt_of_le (by norm_num) hh
  have h1 : (1 : ℝ) ≤ h := le_trans (by norm_num) hh
  have e : h ^ b = h ^ (b - a) * h ^ a := by rw [← Real.rpow_add h0, sub_add_cancel]
  have h100 : (100 : ℝ) ≤ h ^ (b - a) := by
    have : (100 : ℝ) = (10 ^ 4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (10 ^ 4 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact (Real.rpow_le_rpow (by norm_num) hh (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  rw [e]
  exact mul_le_mul_of_nonneg_right (hc.trans h100) (Real.rpow_nonneg h0.le _)

private lemma rpow_mul_eq {h : ℝ} (h0 : 0 < h) {a b c : ℝ} (e : a + b = c) : h ^ a * h ^ b = h ^ c := by
  rw [← Real.rpow_add h0, e]

/-- A block is not larger than the matrix between the projections at its two sites. -/
lemma norm_block_le_sandwich (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block Y x y‖ ≤ ‖siteProj M x * Y * siteProj M y‖ := by
  have e : block Y x y = block (siteProj M x * Y * siteProj M y) x y := by
    ext a b
    simp [block, siteProj]
  rw [e]
  exact QD.Lib.norm_block_le _ x y

/-- The normalized trace at a site is at most the norm of the block. -/
lemma norm_siteTrace_le (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : ‖siteTrace Y x‖ ≤ ‖block Y x x‖ := by
  have h1 : ‖∑ a : Fin M, Y (x, a) (x, a)‖ ≤ M * ‖block Y x x‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin M, ‖Y (x, a) (x, a)‖ ≤ ∑ _a : Fin M, ‖block Y x x‖ :=
          Finset.sum_le_sum fun a _ => QD.Lib.Walk.norm_entry_le_norm (block Y x x) a a
      _ = M * ‖block Y x x‖ := by simp
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hM)]
    exact h1

/-- The trial resolvent at the parameter `z'` and the field `g + b`, against the old resolvent ((12.3)). -/
lemma trial_bounds (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) (s : ℝ) (hs : s ≤ 1) (z z' : ℂ) (g b : Λ → ℂ) (hA : IsUnit (shiftedArg H S s z g))
    {N₀ N₁ u : ℝ} (hG : ‖shiftedResolvent H S s z g‖ ≤ N₀)
    (hP : ∀ x, ‖siteProj M x * shiftedResolvent H S s z g‖ ≤ N₁ ∧ ‖shiftedResolvent H S s z g * siteProj M x‖ ≤ N₁)
    (hu : ‖z' - z‖ + (1 - s) * ‖b‖ ≤ u) (huN : u * N₀ ≤ 1 / 2) :
    IsUnit (shiftedArg H S s z' (g + b)) ∧
      ‖shiftedResolvent H S s z' (g + b) - shiftedResolvent H S s z g‖ ≤ 2 * N₀ ^ 2 * u ∧
      HasEnds (shiftedResolvent H S s z' (g + b) - shiftedResolvent H S s z g) (2 * N₀ * N₁ * u) ∧
      HasEnds (shiftedResolvent H S s z' (g + b)) (2 * N₁) ∧
      ∀ x y, ‖block (shiftedResolvent H S s z' (g + b) - shiftedResolvent H S s z g) x y‖ ≤ 2 * N₁ ^ 2 * u := by
  have hτ : 0 ≤ 1 - s := by linarith
  set v : Λ × Fin M → ℂ := fun p => (z' - z) + ((1 - s : ℝ) : ℂ) * (cplx S).mulVec b p.1 with hv
  set E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal v with hE
  have harg : shiftedArg H S s z' (g + b) = shiftedArg H S s z g - E := by
    have e1 : E = (z' - z) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) +
        ((1 - s : ℝ) : ℂ) • orbDiag ((cplx S).mulVec b) := by
      ext p q
      rcases eq_or_ne p q with rfl | h
      · simp [hE, hv, orbDiag]
      · simp [hE, orbDiag, h]
    have e2 : (orbDiag ((cplx S).mulVec (g + b)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        orbDiag ((cplx S).mulVec g) + orbDiag ((cplx S).mulVec b) := by
      rw [Matrix.mulVec_add]
      exact (Matrix.diagonal_add _ _).symm
    rw [shiftedArg, shiftedArg, e1, e2]
    module
  have hSrow : ∀ x, ∑ y, ‖cplx S x y‖ ≤ 1 := by
    intro x
    refine (Finset.sum_congr rfl fun y _ => ?_).trans_le (hS1 x).le
    simp [cplx, abs_of_nonneg (hS0 x y)]
  have hEu : ‖E‖ ≤ u := by
    refine le_trans ?_ hu
    rw [hE, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)))).2 fun p => ?_
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
    refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((cplx S).mulVec b) p.1).trans ?_) hτ
    exact (norm_mulVec_le_of_row_sum (cplx S) zero_le_one hSrow b).trans_eq (one_mul _)
  have hu0 : 0 ≤ u := (norm_nonneg E).trans hEu
  obtain ⟨hU, hG', e1, e2⟩ := inv_sub_facts (shiftedArg H S s z g) E hA hG hEu huN
  rw [← harg] at hU hG' e1 e2
  change ‖shiftedResolvent H S s z' (g + b)‖ ≤ _ at hG'
  change shiftedResolvent H S s z' (g + b) - shiftedResolvent H S s z g =
    shiftedResolvent H S s z g * E * shiftedResolvent H S s z' (g + b) at e1
  change shiftedResolvent H S s z' (g + b) - shiftedResolvent H S s z g =
    shiftedResolvent H S s z' (g + b) * E * shiftedResolvent H S s z g at e2
  set G := shiftedResolvent H S s z g
  set G' := shiftedResolvent H S s z' (g + b)
  obtain ⟨d0, dP, dQ, dPQ⟩ := resolvent_diff_bounds (N₁ := N₁) G G' E e1 e2 hG hG' hEu huN
  have hends : HasEnds (G' - G) (2 * N₀ * N₁ * u) := fun x => ⟨dP _ (hP x).1, dQ _ (hP x).2⟩
  refine ⟨hU, d0, hends, fun x => ?_, fun x y => (norm_block_le_sandwich _ x y).trans (dPQ _ _ (hP x).1 (hP y).2)⟩
  have hN1 : 0 ≤ N₁ := (norm_nonneg _).trans (hP x).1
  have hsmall : 2 * N₀ * N₁ * u ≤ N₁ := by
    have := mul_le_mul_of_nonneg_left (show 2 * (u * N₀) ≤ 1 by linarith) hN1
    linarith
  have key : ∀ X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖X‖ ≤ N₁ → ‖Y - X‖ ≤ 2 * N₀ * N₁ * u → ‖Y‖ ≤ 2 * N₁ := by
    intro X Y hX hXY
    have := norm_le_norm_add_norm_sub' Y X
    linarith
  exact ⟨key _ _ (hP x).1 (by rw [← Matrix.mul_sub]; exact (hends x).1),
    key _ _ (hP x).2 (by rw [← Matrix.sub_mul]; exact (hends x).2)⟩

/-- The change of one parameter: the new solution on the branch, the first line of (12.1) and the ends of the old
resolvent, the new one and their difference. -/
lemma one_step (hT : QD.M7bTraceEndsClaim.Stmt) [Nonempty Λ] (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (S : Matrix Λ Λ ℝ) (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) (hM : 0 < M) (C h : ℝ) (hC : 0 < C)
    (hh : 10 ^ 4 ≤ h) (hCh : 4 * C ≤ h ^ (0.097 : ℝ)) (z z' : ℂ) (g : Λ → ℂ) (hz : 0 ≤ z.im) (hz' : 0 ≤ z'.im)
    (hzz : ‖z' - z‖ ≤ C * h ^ (-10 : ℝ)) (hbr : M4.IsStabilityBranch H S (timeOf h) z g)
    (hJ : IsUnit (1 - (tauOf h : ℂ) • (twoRes (shiftedResolvent H S (timeOf h) z g)
      (shiftedResolvent H S (timeOf h) z g) * cplx S)))
    (hblock : ∀ x y, ‖block (shiftedResolvent H S (timeOf h) z g) x y‖ ≤ h ^ (0.001 : ℝ))
    (him : ∀ x, ‖(matImPart (block (shiftedResolvent H S (timeOf h) z g) x x))⁻¹‖ ≤ h ^ (0.001 : ℝ))
    (hsolve : normInfInf (traceSolve S (timeOf h) (shiftedResolvent H S (timeOf h) z g)) ≤ h ^ (0.001 : ℝ)) :
    ∃ g' : Λ → ℂ, M4.IsStabilityBranch H S (timeOf h) z' g' ∧
      (∀ x x' y, ‖g' x - g x‖ + matOpNorm (block (shiftedResolvent H S (timeOf h) z' g' -
        shiftedResolvent H S (timeOf h) z g) x' y) ≤ h ^ (-7 : ℝ)) ∧
      matOpNorm (shiftedResolvent H S (timeOf h) z' g' - shiftedResolvent H S (timeOf h) z g) ≤ h ^ (-5 : ℝ) ∧
      HasEnds (shiftedResolvent H S (timeOf h) z' g' - shiftedResolvent H S (timeOf h) z g) (4 * h ^ (-6.898 : ℝ)) ∧
      HasEnds (shiftedResolvent H S (timeOf h) z g) (2 * h ^ (1.001 : ℝ)) ∧
      HasEnds (shiftedResolvent H S (timeOf h) z' g') (2 * h ^ (1.001 : ℝ)) := by
  have h0 : (0 : ℝ) < h := lt_of_lt_of_le (by norm_num) hh
  have h1 : (1 : ℝ) ≤ h := le_trans (by norm_num) hh
  have pos : ∀ a : ℝ, 0 < h ^ a := fun a => Real.rpow_pos_of_pos h0 a
  have mul : ∀ {a b c : ℝ}, a + b = c → h ^ a * h ^ b = h ^ c := fun e => rpow_mul_eq h0 e
  set s := timeOf h with hs
  have hτ : 1 - s = h ^ (-2 : ℝ) := by
    rw [hs, timeOf]
    ring
  have hτ' : (tauOf h : ℂ) = ((1 - s : ℝ) : ℂ) := by rw [hτ, tauOf]
  have hτ0 : 0 < 1 - s := hτ ▸ pos _
  have hs1 : s ≤ 1 := by linarith
  rw [hτ'] at hJ
  set K : ℝ := h ^ (0.001 : ℝ) with hK
  have hK0 : 0 < K := pos _
  set A := shiftedArg H S s z g with hAdef
  set G := shiftedResolvent H S s z g with hGdef
  have hA : IsUnit A := by
    rcases hbr with hb | hb
    · exact hb.2.1.1
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl hb.1
      rw [hAdef, hzr]
      exact hb.2.2.1.1
  have hg : ∀ x, g x = siteTrace G x := by
    rcases hbr with hb | hb
    · exact hb.2.1.2
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl hb.1
      rw [hGdef, hzr]
      exact hb.2.2.1.2
  -- the weight of the Ward identity
  set d : Λ → ℝ := fun x => z.im + (1 - s) * (S.mulVec fun y => (g y).im) x with hd
  have hd0 : ∀ x, 0 < d x := by
    intro x
    rcases hbr with hb | hb
    · have : 0 ≤ (S.mulVec fun y => (g y).im) x :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hS0 x y) (hb.2.2 y)
      exact add_pos_of_pos_of_nonneg hb.1 (mul_nonneg hτ0.le this)
    · exact add_pos_of_nonneg_of_pos hz (mul_pos hτ0 (hb.2.2.2.1 x))
  have hGinv : IsUnit G := Matrix.isUnit_nonsing_inv_iff.2 hA
  obtain ⟨W1, W2⟩ := QD.Lib.ward_matrix A d hA (QD.Lib.ShiftedArg.arg_sub_conj H hH S s z g)
  change matImPart G = Gᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * G at W1
  change matImPart G = G * orbDiag (fun x => ((d x : ℝ) : ℂ)) * Gᴴ at W2
  have hIm : ∀ x, K⁻¹ ≤ (g x).im := fun x => by
    rw [hg x]
    exact inv_le_im_siteTrace hM G hGinv d hd0 W1 hK0 x (him x)
  set δ : ℝ := (1 - s) / K with hδ
  have hδ0 : 0 < δ := div_pos hτ0 hK0
  have hdδ : ∀ x, δ ≤ d x := by
    intro x
    have h2 : K⁻¹ ≤ (S.mulVec fun y => (g y).im) x := by
      calc K⁻¹ = ∑ y, S x y * K⁻¹ := by rw [← Finset.sum_mul, hS1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hIm y) (hS0 x y)
    have := mul_le_mul_of_nonneg_left h2 hτ0.le
    simp only [hδ, hd, div_eq_mul_inv]
    linarith
  -- the bounds on the old resolvent
  set N₀ : ℝ := h ^ (2.001 : ℝ) with hN0
  set N₁ : ℝ := h ^ (1.001 : ℝ) with hN1
  have hδN : δ⁻¹ = N₀ := by
    rw [hδ, hτ, hK, hN0, inv_div, div_eq_mul_inv, ← Real.rpow_neg h0.le]
    exact mul (by norm_num)
  have hG : ‖G‖ ≤ N₀ := hδN ▸ norm_le_of_ward G d hδ0 hdδ W1
  have hKδ : K / δ = N₁ ^ 2 := by
    rw [div_eq_mul_inv, hδN, sq, hK, hN0, hN1, mul (show (0.001 : ℝ) + 2.001 = 2.002 by norm_num),
      mul (show (1.001 : ℝ) + 1.001 = 2.002 by norm_num)]
  have hend : ∀ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, matImPart G = Yᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * Y →
      ∀ x, ‖Y * siteProj M x‖ ≤ N₁ := by
    intro Y hY x
    have h2 := (sq_norm_mul_siteProj_le G Y d hδ0 hdδ hY x).trans (hblock x x)
    refine (sq_le_sq₀ (norm_nonneg _) (pos _).le).1 ?_
    rw [← hKδ, le_div_iff₀ hδ0, mul_comm]
    exact h2
  have hP : ∀ x, ‖siteProj M x * G‖ ≤ N₁ ∧ ‖G * siteProj M x‖ ≤ N₁ := by
    intro x
    refine ⟨?_, hend G W1 x⟩
    have h2 := hend Gᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact W2) x
    have e : siteProj M x * G = (Gᴴ * siteProj M x)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, QD.Lib.M8Shared.conjTranspose_siteProj]
    rwa [e, Matrix.l2_opNorm_conjTranspose]
  -- the sizes of the perturbation
  have hC' : C ≤ h ^ (0.097 : ℝ) := by linarith
  have hzz9 : ‖z' - z‖ ≤ h ^ (-9.9 : ℝ) := by
    refine hzz.trans ((mul_le_mul_of_nonneg_right hC' (pos _).le).trans ?_)
    rw [mul (show (0.097 : ℝ) + -10 = -9.903 by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hu9 : (2 * h ^ (-9 : ℝ)) * N₀ ≤ 1 / 2 := by
    have h2 := const_mul_rpow_le (c := 4) (a := -6.999) (b := 0) hh (by norm_num) (by norm_num)
    rw [Real.rpow_zero] at h2
    rw [mul_assoc, hN0, mul (show (-9 : ℝ) + 2.001 = -6.999 by norm_num)]
    linarith
  have h99 : h ^ (-9.9 : ℝ) ≤ h ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have htrial := fun (b : Λ → ℂ) (u : ℝ) (hu : ‖z' - z‖ + (1 - s) * ‖b‖ ≤ u) (huN : u * N₀ ≤ 1 / 2) =>
    trial_bounds H S hS0 hS1 s hs1 z z' g b hA hG hP hu huN
  have hball : ∀ b : Λ → ℂ, ‖b‖ ≤ h ^ (-7 : ℝ) → ‖z' - z‖ + (1 - s) * ‖b‖ ≤ 2 * h ^ (-9 : ℝ) := by
    intro b hb
    have h2 : (1 - s) * ‖b‖ ≤ h ^ (-9 : ℝ) := by
      rw [hτ, ← mul (show (-2 : ℝ) + -7 = -9 by norm_num)]
      exact mul_le_mul_of_nonneg_left hb (pos _).le
    linarith
  -- the frozen inverse Jacobian
  set X : Matrix Λ Λ ℂ := twoRes G G with hX
  set J : Matrix Λ Λ ℂ := 1 - ((1 - s : ℝ) : ℂ) • (X * cplx S) with hJdef
  set I : Matrix Λ Λ ℂ := traceSolve S s G with hI
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  have hIJ : I * J = 1 := Matrix.nonsing_inv_mul J hJdet
  have hJI : J * I = 1 := Matrix.mul_nonsing_inv J hJdet
  have hIrow : ∀ x, ∑ y, ‖I x y‖ ≤ K := fun x =>
    (Finset.le_sup' (fun i => ∑ j, ‖I i j‖) (Finset.mem_univ x)).trans hsolve
  set Gb : (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun b => shiftedResolvent H S s z' (g + b) with hGb
  have hSrow : ∀ x, ∑ y, ‖cplx S x y‖ ≤ 1 := by
    intro x
    refine (Finset.sum_congr rfl fun y _ => ?_).trans_le (hS1 x).le
    simp [cplx, abs_of_nonneg (hS0 x y)]
  have hq : ∀ b b' : Λ → ℂ, ‖b‖ ≤ h ^ (-7 : ℝ) → ‖b'‖ ≤ h ^ (-7 : ℝ) → ∀ w : Λ → ℂ,
      ‖I.mulVec ((((1 - s : ℝ) : ℂ) • ((twoRes (Gb b) (Gb b') - X) * cplx S)).mulVec w)‖ ≤ 1 / 2 * ‖w‖ := by
    intro b b' hb hb' w
    obtain ⟨-, -, e1, e2, -⟩ := htrial b _ (hball b hb) hu9
    obtain ⟨-, -, e1', e2', -⟩ := htrial b' _ (hball b' hb') hu9
    have hGe : HasEnds G (2 * N₁) := fun x =>
      ⟨(hP x).1.trans (by linarith [pos (1.001 : ℝ)]), (hP x).2.trans (by linarith [pos (1.001 : ℝ)])⟩
    have hrow := (twoRes_sub_sums hT G (Gb b) G (Gb b') e1 e1' e2' hGe).1
    set R : ℝ := 2 * (2 * N₀ * N₁ * (2 * h ^ (-9 : ℝ)) * (2 * N₁)) with hR
    have hR0 : 0 ≤ R := by
      have := pos (2.001 : ℝ)
      have := pos (1.001 : ℝ)
      have := pos (-9 : ℝ)
      rw [hR, hN0, hN1]
      positivity
    have hY : ‖((twoRes (Gb b) (Gb b') - X) * cplx S).mulVec w‖ ≤ R * ‖w‖ := by
      rw [← Matrix.mulVec_mulVec]
      refine (norm_mulVec_le_of_row_sum _ hR0 hrow _).trans (mul_le_mul_of_nonneg_left ?_ hR0)
      exact (norm_mulVec_le_of_row_sum (cplx S) zero_le_one hSrow w).trans_eq (one_mul _)
    have hsmall : K * ((1 - s) * R) ≤ 1 / 2 := by
      have e : K * ((1 - s) * R) = 16 * h ^ (-6.996 : ℝ) := by
        have e1 : N₀ * N₁ = h ^ (3.002 : ℝ) := mul (by norm_num)
        have e2 : h ^ (3.002 : ℝ) * h ^ (-9 : ℝ) = h ^ (-5.998 : ℝ) := mul (by norm_num)
        have e3 : h ^ (-5.998 : ℝ) * N₁ = h ^ (-4.997 : ℝ) := mul (by norm_num)
        have e4 : h ^ (-2 : ℝ) * h ^ (-4.997 : ℝ) = h ^ (-6.997 : ℝ) := mul (by norm_num)
        have e5 : K * h ^ (-6.997 : ℝ) = h ^ (-6.996 : ℝ) := mul (by norm_num)
        have eR : R = 16 * h ^ (-4.997 : ℝ) := by
          rw [← e3, ← e2, ← e1, hR]
          ring
        rw [eR, hτ, ← e5, ← e4]
        ring
      have h2 := const_mul_rpow_le (c := 32) (a := -6.996) (b := 0) hh (by norm_num) (by norm_num)
      rw [Real.rpow_zero] at h2
      rw [e]
      linarith
    rw [Matrix.smul_mulVec]
    refine (norm_mulVec_le_of_row_sum I hK0.le hIrow _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hτ0.le) hK0.le).trans ?_
    have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)
    linarith
  -- the map of (12.2)
  set Φ : (Λ → ℂ) → (Λ → ℂ) := fun b => b + I.mulVec (siteTraces (Gb b) - g - b) with hΦ
  have hdiff : ∀ b b' : Λ → ℂ, ‖b‖ ≤ h ^ (-7 : ℝ) → ‖b'‖ ≤ h ^ (-7 : ℝ) → ‖Φ b - Φ b'‖ ≤ 1 / 2 * ‖b - b'‖ := by
    intro b b' hb hb'
    have hU := (htrial b _ (hball b hb) hu9).1
    have hU' := (htrial b' _ (hball b' hb') hu9).1
    have hres : Gb b - Gb b' = Gb b * orbDiag (((1 - s : ℝ) : ℂ) • (cplx S).mulVec (b - b')) * Gb b' := by
      have e : shiftedArg H S s z' (g + b') - shiftedArg H S s z' (g + b) =
          (orbDiag (((1 - s : ℝ) : ℂ) • (cplx S).mulVec (b - b')) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
        have e1 : (orbDiag (((1 - s : ℝ) : ℂ) • (cplx S).mulVec (b - b')) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
            ((1 - s : ℝ) : ℂ) • (orbDiag ((cplx S).mulVec (g + b)) - orbDiag ((cplx S).mulVec (g + b'))) := by
          rw [show b - b' = (g + b) - (g + b') by abel, Matrix.mulVec_sub]
          unfold orbDiag
          rw [Matrix.diagonal_sub, ← Matrix.diagonal_smul]
          rfl
        rw [e1, shiftedArg, shiftedArg]
        module
      rw [← e]
      exact Matrix.inv_sub_inv (iff_of_true hU hU')
    have htr : siteTraces (Gb b) - siteTraces (Gb b') =
        (twoRes (Gb b) (Gb b')).mulVec (((1 - s : ℝ) : ℂ) • (cplx S).mulVec (b - b')) := by
      funext x
      rw [← QD.Lib.siteTrace_mul_orbDiag_mul, ← hres]
      simp only [Pi.sub_apply, siteTraces, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have e : Φ b - Φ b' =
        I.mulVec ((((1 - s : ℝ) : ℂ) • ((twoRes (Gb b) (Gb b') - X) * cplx S)).mulVec (b - b')) := by
      have hw : b - b' = I.mulVec (J.mulVec (b - b')) := by rw [Matrix.mulVec_mulVec, hIJ, Matrix.one_mulVec]
      have e1 : Φ b - Φ b' = (b - b') + I.mulVec (siteTraces (Gb b) - siteTraces (Gb b') - (b - b')) := by
        have : siteTraces (Gb b) - siteTraces (Gb b') - (b - b') =
            (siteTraces (Gb b) - g - b) - (siteTraces (Gb b') - g - b') := by abel
        rw [this, Matrix.mulVec_sub, hΦ]
        dsimp only
        abel
      have e2 : J.mulVec (b - b') + (siteTraces (Gb b) - siteTraces (Gb b') - (b - b')) =
          (((1 - s : ℝ) : ℂ) • ((twoRes (Gb b) (Gb b') - X) * cplx S)).mulVec (b - b') := by
        rw [htr, hJdef, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mul, smul_sub, Matrix.sub_mulVec,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        abel
      rw [e1, ← e2, Matrix.mulVec_add, ← hw]
    rw [e]
    exact hq b b' hb hb' _
  have h07 : ‖(0 : Λ → ℂ)‖ ≤ h ^ (-7 : ℝ) := by
    rw [norm_zero]
    exact (pos _).le
  have hΦ0 : ‖Φ 0‖ ≤ h ^ (-7.9 : ℝ) / 2 := by
    have hu0 : ‖z' - z‖ * N₀ ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pos _).le) hu9
      linarith [pos (-9 : ℝ)]
    have hbl := (htrial 0 ‖z' - z‖ (by simp) hu0).2.2.2.2
    have h2 : ‖siteTraces (Gb 0) - g - 0‖ ≤ 2 * N₁ ^ 2 * (C * h ^ (-10 : ℝ)) := by
      have h3 : 0 ≤ 2 * N₁ ^ 2 := by positivity
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg h3 (mul_nonneg hC.le (pos _).le))).2 fun x => ?_
      have e : (siteTraces (Gb 0) - g - 0) x = siteTrace (Gb 0 - G) x := by
        simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, siteTraces, hg x, siteTrace, Matrix.sub_apply,
          Finset.sum_sub_distrib, mul_sub]
      rw [e]
      exact (norm_siteTrace_le _ x).trans ((hbl x x).trans (mul_le_mul_of_nonneg_left hzz h3))
    have h3 : K * (2 * N₁ ^ 2 * (C * h ^ (-10 : ℝ))) ≤ h ^ (-7.9 : ℝ) / 2 := by
      have e : K * (2 * N₁ ^ 2 * (C * h ^ (-10 : ℝ))) = 2 * C * h ^ (-7.997 : ℝ) := by
        have e1 : N₁ ^ 2 = h ^ (2.002 : ℝ) := by
          rw [sq]
          exact mul (by norm_num)
        have e2 : h ^ (2.002 : ℝ) * h ^ (-10 : ℝ) = h ^ (-7.998 : ℝ) := mul (by norm_num)
        have e3 : K * h ^ (-7.998 : ℝ) = h ^ (-7.997 : ℝ) := mul (by norm_num)
        rw [e1, ← e3, ← e2]
        ring
      have h4 := mul_le_mul_of_nonneg_right hCh (pos (-7.997 : ℝ)).le
      rw [mul (show (0.097 : ℝ) + -7.997 = -7.9 by norm_num)] at h4
      rw [e]
      linarith
    have e : Φ 0 = I.mulVec (siteTraces (Gb 0) - g - 0) := by simp only [hΦ, zero_add]
    rw [e]
    exact (norm_mulVec_le_of_row_sum I hK0.le hIrow _).trans ((mul_le_mul_of_nonneg_left h2 hK0.le).trans h3)
  -- the fixed point
  have h79 : h ^ (-7.9 : ℝ) ≤ h ^ (-7 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hsize : ∀ b : Λ → ℂ, ‖b‖ ≤ h ^ (-7 : ℝ) → ‖Φ b‖ ≤ 1 / 2 * ‖b‖ + h ^ (-7.9 : ℝ) / 2 := by
    intro b hb
    have h2 := hdiff b 0 hb h07
    rw [sub_zero] at h2
    have h3 := norm_le_norm_add_norm_sub' (Φ b) (Φ 0)
    linarith
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 (h ^ (-7 : ℝ))) (Metric.closedBall 0 (h ^ (-7 : ℝ))) := by
    intro b hb
    rw [mem_closedBall_zero_iff] at hb ⊢
    have := hsize b hb
    linarith
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have ha := mem_closedBall_zero_iff.1 a.2
    have hb := mem_closedBall_zero_iff.1 b.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (hdiff _ _ ha hb).trans_eq (by norm_num)
  obtain ⟨b, hbmem, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (x := 0) (mem_closedBall_zero_iff.2 h07) (edist_ne_top _ _)
  have hb7 := mem_closedBall_zero_iff.1 hbmem
  have hb : ‖b‖ ≤ h ^ (-7.9 : ℝ) := by
    have h2 := hsize b hb7
    rw [hfix.eq] at h2
    linarith
  have htrace : siteTraces (Gb b) - g - b = 0 := by
    have h2 : I.mulVec (siteTraces (Gb b) - g - b) = 0 := by
      have h3 : b + I.mulVec (siteTraces (Gb b) - g - b) = b := hfix.eq
      exact add_eq_left.1 h3
    have h3 := congrArg J.mulVec h2
    rwa [Matrix.mulVec_mulVec, hJI, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
  -- the improved radius
  have hu : ‖z' - z‖ + (1 - s) * ‖b‖ ≤ 2 * h ^ (-9.9 : ℝ) := by
    have h2 : (1 - s) * ‖b‖ ≤ h ^ (-9.9 : ℝ) := by
      rw [hτ, ← mul (show (-2 : ℝ) + -7.9 = -9.9 by norm_num)]
      exact mul_le_mul_of_nonneg_left hb (pos _).le
    linarith
  have huN : (2 * h ^ (-9.9 : ℝ)) * N₀ ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (pos _).le) hu9
  obtain ⟨hU, d0, dends, ends', dblock⟩ := htrial b _ hu huN
  have hsolves : SolvesShifted H S s z' (g + b) := by
    refine ⟨hU, fun x => ?_⟩
    have h2 := congrFun htrace x
    simp only [Pi.sub_apply, Pi.zero_apply, siteTraces] at h2
    rw [Pi.add_apply]
    linear_combination -h2
  have him' : ∀ x, 0 < ((g + b) x).im := by
    intro x
    have h2 : |(b x).im| ≤ h ^ (-7.9 : ℝ) := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm b x).trans hb)
    have h3 : h ^ (-7.9 : ℝ) < K⁻¹ := by
      rw [hK, ← Real.rpow_neg h0.le]
      exact Real.rpow_lt_rpow_of_exponent_lt (lt_of_lt_of_le (by norm_num) hh) (by norm_num)
    have h4 := (abs_le.1 h2).1
    have h5 := hIm x
    rw [Pi.add_apply, Complex.add_im]
    linarith
  have hbranch : M4.IsStabilityBranch H S s z' (g + b) := by
    rcases hz'.lt_or_eq with hz0 | hz0
    · exact Or.inl ⟨hz0, hsolves, fun x => (him' x).le⟩
    · have hzr : z' = ((z'.re : ℝ) : ℂ) := Complex.ext rfl hz0.symm
      refine Or.inr ⟨hz0.symm, by linarith, hzr ▸ hsolves, fun x => ?_, ?_⟩
      · obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, (0 : ℝ) < S x y :=
          Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero, hS1]; exact one_pos)
        exact Finset.sum_pos' (fun y _ => mul_nonneg (hS0 x y) (him' y).le)
          ⟨y, Finset.mem_univ _, mul_pos hy (him' y)⟩
      · rw [← hzr]
        change IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gb b) (Gb b) * cplx S))
        refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 ?_
        have hker : (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gb b) (Gb b) * cplx S)).mulVec (v - w) = 0 := by
          rw [Matrix.mulVec_sub, hvw, sub_self]
        set y := v - w
        have e : J.mulVec y = (((1 - s : ℝ) : ℂ) • ((twoRes (Gb b) (Gb b) - X) * cplx S)).mulVec y := by
          have h2 : J = (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gb b) (Gb b) * cplx S)) +
              ((1 - s : ℝ) : ℂ) • ((twoRes (Gb b) (Gb b) - X) * cplx S) := by
            rw [hJdef, Matrix.sub_mul, smul_sub]
            abel
          rw [h2, Matrix.add_mulVec, hker, zero_add]
        have h3 := hq b b hb7 hb7 y
        rw [← e, Matrix.mulVec_mulVec, hIJ, Matrix.one_mulVec] at h3
        exact norm_le_zero_iff.1 (by linarith)
  -- the sizes of the differences
  have hN00 : 2 * N₀ ^ 2 * (2 * h ^ (-9.9 : ℝ)) = 4 * h ^ (-5.898 : ℝ) := by
    have e1 : N₀ ^ 2 = h ^ (4.002 : ℝ) := by
      rw [sq]
      exact mul (by norm_num)
    have e2 : h ^ (4.002 : ℝ) * h ^ (-9.9 : ℝ) = h ^ (-5.898 : ℝ) := mul (by norm_num)
    rw [e1, ← e2]
    ring
  have hN01 : 2 * N₀ * N₁ * (2 * h ^ (-9.9 : ℝ)) = 4 * h ^ (-6.898 : ℝ) := by
    have e1 : N₀ * N₁ = h ^ (3.002 : ℝ) := mul (by norm_num)
    have e2 : h ^ (3.002 : ℝ) * h ^ (-9.9 : ℝ) = h ^ (-6.898 : ℝ) := mul (by norm_num)
    rw [← e2, ← e1]
    ring
  have hN11 : 2 * N₁ ^ 2 * (2 * h ^ (-9.9 : ℝ)) = 4 * h ^ (-7.898 : ℝ) := by
    have e1 : N₁ ^ 2 = h ^ (2.002 : ℝ) := by
      rw [sq]
      exact mul (by norm_num)
    have e2 : h ^ (2.002 : ℝ) * h ^ (-9.9 : ℝ) = h ^ (-7.898 : ℝ) := mul (by norm_num)
    rw [e1, ← e2]
    ring
  refine ⟨g + b, hbranch, fun x x' y => ?_, ?_, hN01 ▸ dends, fun x => ?_, ends'⟩
  · have h2 : ‖(g + b) x - g x‖ ≤ h ^ (-7.898 : ℝ) := by
      rw [Pi.add_apply, add_sub_cancel_left]
      exact (norm_le_pi_norm b x).trans (hb.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)))
    have h3 := (dblock x' y).trans_eq hN11
    have h4 := const_mul_rpow_le (c := 5) (a := -7.898) (b := -7) hh (by norm_num) (by norm_num)
    exact (add_le_add h2 h3).trans (le_trans (by linarith) h4)
  · exact (d0.trans_eq hN00).trans (const_mul_rpow_le hh (by norm_num) (by norm_num))
  · exact ⟨(hP x).1.trans (by linarith [pos (1.001 : ℝ)]), (hP x).2.trans (by linarith [pos (1.001 : ℝ)])⟩

end QD.Paramchange
