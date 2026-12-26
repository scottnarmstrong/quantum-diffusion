module

public import QD.Statements.M8.M8InterpClaim
public import QD.Statements.M8.M8Jacobian
public import QD.Proofs.M8Jacobian.Arith
public import QD.Proofs.M8Jacobian.Prob
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.Walk

/-!
# Lemma 13.12: the diagonal Jacobian

§13.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal ENNReal

namespace QD.M8Jacobian

/-- Lemma 13.12, §13.7. -/
theorem proof : QD.M8InterpClaim.Stmt → QD.M8Jacobian.Stmt := by
  intro hI cstar hc0 _ a b _ _ _ ctr Ctr _ _
  refine ⟨1, one_pos, fun _ _ _ _ _ Cη hCη D hD Ccut hCcut => ⟨D + 6, by linarith, 1, ?_⟩⟩
  have hCc : 0 < Ccut := by linarith
  obtain ⟨Θ₀, hΘ₀⟩ := eventually_atTop.1 (eventually_large Ccut)
  refine ⟨Θ₀, fun M hM Θ hΘ η hrange E _ n Λ _ corner ε _ _ c hc hdeg Ω mΩ P ℱ W hW => ?_⟩
  intro S H G Λ' p hp A ccut
  obtain ⟨h17, h3C, h4, hlog⟩ := hΘ₀ Θ hΘ
  have h1Θ : (1 : ℝ) ≤ Θ := by linarith
  have h0Θ : (0 : ℝ) < Θ := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM
  have hη : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hrange.2.1
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hzim : 0 < z.im := by simpa [hz] using hη
  have hSdiag : ∀ x : Λ, 1 / 2 ≤ S x x :=
    QD.Lib.Walk.half_le_walkMatrix_diag (fun x j => hc0.le.trans (hc x j)) hdeg
  set X : Ω → CubeDirection Λ M → ℝ := fun ω ι => W ι.toLattice 1 ω with hX
  -- the law of the variables
  have : IsProbabilityMeasure P := hW.1
  have hb := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  have hl : ∀ ι : CubeDirection Λ M, HasLaw (fun ω => W ι.toLattice 1 ω) (gaussianReal 0 1) P := fun ι =>
    (hb.2.1 ι).toIsPreBrownianReal.hasLaw_eval 1
  have hXm : Measurable X := Measurable.of_eval fun ι => (hb.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hlaw : P.map X = Measure.pi fun _ : CubeDirection Λ M => gaussianReal 0 1 := by
    have hind := hb.2.2.1.comp (fun _ f => f 1) (fun _ => measurable_pi_apply 1)
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun ι => (hl ι).aemeasurable).1 hind]
    congr 1
    funext ι
    exact (hl ι).map_eq
  -- the choices
  set O := {q : Λ × Fin M // q.1.1 ∈ M8.countCube corner ε Θ} with hO
  set Nmax := M8.mCells Θ * M8.mRows Θ with hNmax
  set J := ⌈3 * Ccut * Θ⌉₊ + 1 with hJ
  set dy : ℕ → ℝ := fun j => ccut * 2 ^ j with hdy
  have hccut : 0 < ccut := Real.exp_pos _
  have hdy0 : ∀ j, 0 < dy j := fun j => mul_pos hccut (pow_pos two_pos _)
  set lam : (N : ℕ) → (Fin N → Fin J) → ℝ := fun N j =>
    (2 ^ N)⁻¹ * (√(2 * (M : ℝ)))⁻¹ ^ N * Real.exp ((D + 6) * Θ) * ∏ i, dy (j i) with hlam
  have hsq : 0 < √(2 * (M : ℝ)) := Real.sqrt_pos.2 (by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith)
  have hlam0 : ∀ N j, 0 < lam N j := fun N j =>
    mul_pos (mul_pos (mul_pos (inv_pos.2 (pow_pos two_pos _)) (pow_pos (inv_pos.2 hsq) _)) (Real.exp_pos _))
      (Finset.prod_pos fun i _ => hdy0 _)
  have hsc0 : ∀ q, (√(2 * (M : ℝ)))⁻¹ ≤ scOf (M := M) S q := by
    intro q
    rw [scOf, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [mul_inv, ← one_div (2 : ℝ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hSdiag q.1) hM0.le
  set wx : (Fin p → Λ × Fin M) → (CubeDirection Λ M → ℝ) → Λ × Fin M → ℂ :=
    fun 𝓔 x => M8.interpRow η (resOf S z x) A 𝓔 with hwx
  set Gp : (Fin p → Λ × Fin M) → (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun 𝓔 x => M8.interpResolvent η (resOf S z x) A 𝓔 with hGp
  let I : ℕ → Type := fun N =>
    (Fin p → O) × (Fin N → O) × (Fin N → O) × (Fin N → Bool) × (Fin N → Fin J)
  set T : (N : ℕ) → I N → Set (CubeDirection Λ M → ℝ) := fun N d =>
    badSet S z η A (fun l => (d.1 l).1) (fun k => (d.2.1 k).1) (fun k => (d.2.2.1 k).1) d.2.2.2.1
      (lam N d.2.2.2.2) (fun i => dy (d.2.2.2.2 i)) with hT
  -- the probability of one choice
  set bnd : ℕ → ℝ := fun N =>
    (8 * √(2 * (M : ℝ)) * (2 * ((p : ℝ) + 1) * N + 1)) ^ N * Real.exp (-((D + 6) * Θ)) with hbnd
  have hbnd0 : ∀ N, 0 ≤ bnd N := fun N => by positivity
  have hone : ∀ N (d : I N), Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1) (T N d) ≤
      ENNReal.ofReal (bnd N) := by
    intro N d
    refine (measure_badSet_le hI S E hη A _ _ _ _ (hlam0 N _) fun i => hdy0 _).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [div_eq_iff (hlam0 N _).ne']
    have hexp : Real.exp ((D + 6) * Θ) * Real.exp (-((D + 6) * Θ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h8 : (2 : ℝ)⁻¹ ^ N * (√(2 * (M : ℝ)))⁻¹ ^ N * (8 * √(2 * (M : ℝ))) ^ N = 4 ^ N := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [hlam, hbnd]
    rw [mul_pow (8 * √(2 * (M : ℝ))), ← inv_pow]
    linear_combination (-((2 * ((p : ℝ) + 1) * N + 1) ^ N * ∏ i, dy (d.2.2.2.2 i)) *
        ((2 : ℝ)⁻¹ ^ N * (√(2 * (M : ℝ)))⁻¹ ^ N * (8 * √(2 * (M : ℝ))) ^ N)) * hexp -
      ((2 * ((p : ℝ) + 1) * N + 1) ^ N * ∏ i, dy (d.2.2.2.2 i)) * h8
  -- every bad input lies in one of the sets
  have hsub : ∀ ω, (∃ (𝓔₀ : Fin p → Λ × Fin M), Function.Injective 𝓔₀ ∧
        (∀ i, (𝓔₀ i).1.1 ∈ M8.cornerSubcube corner ε Θ) ∧
        IsUnit ((((A * (((Real.sqrt η : ℝ) : ℂ) • G ω)).submatrix Fin.castSucc id)).submatrix id 𝓔₀) ∧
        ∃ (N : ℕ) (e e' : Fin N → Λ × Fin M), N ≤ Nmax ∧
          Function.Injective e ∧ Function.Injective e' ∧ (∀ i, (e i).1.1 ∈ Λ' ∧ (e' i).1.1 ∈ Λ') ∧
          (∀ i, ‖M8.interpRow η (G ω) A 𝓔₀ (e' i)‖ ≤ ccut⁻¹) ∧
          ¬ (‖((M8.interpResolvent η (G ω) A 𝓔₀).submatrix e e').det‖ * ∏ i, ‖M8.interpRow η (G ω) A 𝓔₀ (e i)‖ ≤
              Real.exp ((D + 6) * Θ) * ∏ i, max ccut ‖M8.interpRow η (G ω) A 𝓔₀ (e' i)‖)) →
      X ω ∈ ⋃ N ∈ Finset.Icc 1 Nmax, ⋃ d : I N, T N d := by
    rintro ω ⟨𝓔, _, h𝓔c, hunit, N, e, e', hN, hei, _, hmem, hbound, hbad⟩
    have hGω : G ω = resOf S z (X ω) := rfl
    rw [hGω] at hunit hbound hbad
    have hN1 : 1 ≤ N := by
      by_contra h
      obtain rfl : N = 0 := by omega
      refine hbad ?_
      rw [Matrix.det_isEmpty, norm_one, Fin.prod_univ_zero, Fin.prod_univ_zero, mul_one, mul_one]
      exact Real.one_le_exp (mul_nonneg (by linarith) h0Θ.le)
    have hdyad : ∀ i, ∃ l : Fin J, dy l ≤ max ccut ‖wx 𝓔 (X ω) (e' i)‖ ∧
        max ccut ‖wx 𝓔 (X ω) (e' i)‖ ≤ 2 * dy l := by
      intro i
      have hc1 : ccut ≤ ccut⁻¹ := by
        have h : ccut ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hCc.le h0Θ.le))
        exact h.trans ((one_le_inv₀ hccut).2 h)
      obtain ⟨l, hl, h1, h2⟩ := exists_dyadic (C := Ccut) (Θ := Θ)
        (v := max ccut ‖wx 𝓔 (X ω) (e' i)‖) (mul_nonneg hCc.le h0Θ.le) (le_max_left _ _) (max_le hc1 (hbound i))
      exact ⟨⟨l, hl⟩, h1, h2⟩
    choose jj hj1 hj2 using hdyad
    set Jc : Matrix (Fin N) (Fin N) ℂ := (Matrix.of fun k i => -((scOf S (e k) : ℝ) : ℂ) * wx 𝓔 (X ω) (e k) *
      Gp 𝓔 (X ω) (e k) (e' i))ᵀ with hJc
    obtain ⟨σ, hσ⟩ := exists_part_det Jc
    have hnorm : ‖Jc.det‖ = (∏ k, scOf S (e k)) * (‖((Gp 𝓔 (X ω)).submatrix e e').det‖ * ∏ k, ‖wx 𝓔 (X ω) (e k)‖) := by
      have h1 : Jc.det = (∏ k, (-((scOf S (e k) : ℝ) : ℂ) * wx 𝓔 (X ω) (e k))) *
          ((Gp 𝓔 (X ω)).submatrix e e').det := by
        rw [hJc, Matrix.det_transpose]
        exact Matrix.det_mul_column _ _
      have h2 : ∀ k, ‖-((scOf S (e k) : ℝ) : ℂ) * wx 𝓔 (X ω) (e k)‖ = scOf S (e k) * ‖wx 𝓔 (X ω) (e k)‖ := by
        intro k
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ scOf S (e k) from Real.sqrt_nonneg _)]
      rw [h1, norm_mul, norm_prod, Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib]
      ring
    have hbig : Real.exp ((D + 6) * Θ) * ∏ i, dy (jj i) ≤
        ‖((Gp 𝓔 (X ω)).submatrix e e').det‖ * ∏ k, ‖wx 𝓔 (X ω) (e k)‖ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) (not_le.1 hbad).le
      exact Finset.prod_le_prod₀ (fun i _ => (hdy0 _).le) fun i _ => hj1 i
    have hscprod : (√(2 * (M : ℝ)))⁻¹ ^ N ≤ ∏ k, scOf S (e k) := by
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin N => (√(2 * (M : ℝ)))⁻¹)
        (g := fun k => scOf S (e k)) (fun _ _ => (inv_pos.2 hsq).le) fun k _ => hsc0 (e k)
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    have hlamle : lam N jj ≤ |(Matrix.of fun i k => part (σ i) (Jc i k)).det| := by
      have h1 : (√(2 * (M : ℝ)))⁻¹ ^ N * (Real.exp ((D + 6) * Θ) * ∏ i, dy (jj i)) ≤ ‖Jc.det‖ := by
        rw [hnorm]
        exact mul_le_mul hscprod hbig
          (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => (hdy0 _).le))
          (Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _)
      have h2 := h1.trans hσ
      have e2 : lam N jj = (2 ^ N)⁻¹ * ((√(2 * (M : ℝ)))⁻¹ ^ N * (Real.exp ((D + 6) * Θ) * ∏ i, dy (jj i))) := by
        change (2 ^ N)⁻¹ * (√(2 * (M : ℝ)))⁻¹ ^ N * Real.exp ((D + 6) * Θ) * ∏ i, dy (jj i) = _
        ring
      rw [e2, inv_mul_le_iff₀ (pow_pos two_pos N)]
      exact h2
    have h𝓔O : ∀ l, (𝓔 l).1.1 ∈ M8.countCube corner ε Θ := fun l => cornerSubcube_subset h1Θ corner ε (h𝓔c l)
    set d : I N := (fun l => ⟨𝓔 l, h𝓔O l⟩, fun k => ⟨e k, (hmem k).1⟩, fun k => ⟨e' k, (hmem k).2⟩, σ, jj) with hd
    refine Set.mem_iUnion₂.2 ⟨N, Finset.mem_Icc.2 ⟨hN1, hN⟩, Set.mem_iUnion.2 ⟨d, ?_⟩⟩
    refine ⟨hei, ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero, hlamle, fun i => ?_⟩
    have h1 : |part (σ i) (wx 𝓔 (X ω) (e' i))| ≤ ‖wx 𝓔 (X ω) (e' i)‖ := by
      unfold part
      split_ifs
      · exact Complex.abs_im_le_norm _
      · exact Complex.abs_re_le_norm _
    exact h1.trans ((le_max_right _ _).trans (hj2 i))
  -- the union bound
  have hU : Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1)
      (⋃ N ∈ Finset.Icc 1 Nmax, ⋃ d : I N, T N d) ≤
      ENNReal.ofReal (∑ N ∈ Finset.Icc 1 Nmax,
        ((Fintype.card O : ℝ) ^ p * (Fintype.card O : ℝ) ^ N * (Fintype.card O : ℝ) ^ N * 2 ^ N * (J : ℝ) ^ N) *
          bnd N) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun N _ => mul_nonneg (by positivity) (hbnd0 N)]
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun N _ => ?_)
    let : Fintype (I N) := inferInstanceAs (Fintype
      ((Fin p → O) × (Fin N → O) × (Fin N → O) × (Fin N → Bool) × (Fin N → Fin J)))
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun d _ => hone N d).trans_eq ?_)
    have hcard : Fintype.card (I N) =
        Fintype.card O ^ p * Fintype.card O ^ N * Fintype.card O ^ N * 2 ^ N * J ^ N := by
      change Fintype.card ((Fin p → O) × (Fin N → O) × (Fin N → O) × (Fin N → Bool) × (Fin N → Fin J)) = _
      simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool]
      ring
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  -- arithmetic
  have hOcard : (Fintype.card O : ℝ) ≤ Θ ^ 4 := card_orbitals_le h1Θ corner ε Λ hrange.1
  have hNmaxR : (Nmax : ℝ) ≤ 4 * Θ ^ (0.93 : ℝ) := by
    have hcell : ∀ r : ℝ, 0 ≤ r → (⌈Θ ^ r⌉₊ : ℝ) ≤ 2 * Θ ^ r := fun r hr => by
      have h1 := Real.one_le_rpow h1Θ hr
      have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg h0Θ.le r)
      linarith
    rw [hNmax, Nat.cast_mul]
    refine (mul_le_mul (hcell 0.80 (by norm_num)) (hcell 0.13 (by norm_num)) (Nat.cast_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show (0.93 : ℝ) = 0.80 + 0.13 by norm_num, Real.rpow_add h0Θ]
    ring
  have hpR : (p : ℝ) ≤ Θ ^ (0.003 : ℝ) := hp.le
  have hJR : (J : ℝ) ≤ Θ ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 3 * Ccut * Θ by positivity)
    rw [hJ, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right h3C h0Θ.le]
  have hsqR : 8 * √(2 * (M : ℝ)) ≤ Θ ^ 2 := by
    have hMΘ : (M : ℝ) ≤ Θ := hrange.1.trans
      ((Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num : (0.001 : ℝ) ≤ 1)).trans_eq (Real.rpow_one Θ))
    have h2 : √(2 * (M : ℝ)) ≤ Θ ^ 2 / 8 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h3 : 128 * Θ ≤ Θ ^ 4 := by
        have h4 : (17 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h17 3
        have h5 : (17 : ℝ) ^ 3 * Θ ≤ Θ ^ 4 := by
          rw [pow_succ Θ 3]
          exact mul_le_mul_of_nonneg_right h4 h0Θ.le
        linarith
      rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have hsum : ∑ N ∈ Finset.Icc 1 Nmax,
      ((Fintype.card O : ℝ) ^ p * (Fintype.card O : ℝ) ^ N * (Fintype.card O : ℝ) ^ N * 2 ^ N * (J : ℝ) ^ N) *
        ((8 * √(2 * (M : ℝ)) * (2 * ((p : ℝ) + 1) * N + 1)) ^ N) ≤ Real.exp Θ := by
    refine union_count h17 h4 hlog hpR hNmaxR _ fun N hN => ?_
    have hNR : (N : ℝ) ≤ 4 * Θ ^ (0.93 : ℝ) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.1 hN).2) hNmaxR
    have hK : 2 * ((p : ℝ) + 1) * N + 1 ≤ Θ ^ 2 := by
      have h93 : (1 : ℝ) ≤ Θ ^ (0.93 : ℝ) := Real.one_le_rpow h1Θ (by norm_num)
      have h003 : (1 : ℝ) ≤ Θ ^ (0.003 : ℝ) := Real.one_le_rpow h1Θ (by norm_num)
      have hprod : Θ ^ (0.003 : ℝ) * Θ ^ (0.93 : ℝ) ≤ Θ := by
        rw [← Real.rpow_add h0Θ]
        exact (Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num)).trans_eq (Real.rpow_one Θ)
      have h5 : ((p : ℝ) + 1) * N ≤ (2 * Θ ^ (0.003 : ℝ)) * (4 * Θ ^ (0.93 : ℝ)) :=
        mul_le_mul (by linarith) hNR (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have hstep : (Fintype.card O : ℝ) * (Fintype.card O : ℝ) * 2 * (J : ℝ) *
        (8 * √(2 * (M : ℝ)) * (2 * ((p : ℝ) + 1) * N + 1)) ≤ Θ ^ 15 := by
      have e15 : Θ ^ 15 = Θ ^ 4 * Θ ^ 4 * Θ * Θ ^ 2 * (Θ ^ 2 * Θ ^ 2) := by ring
      rw [e15]
      gcongr
      linarith
    calc _ = (Fintype.card O : ℝ) ^ p * ((Fintype.card O : ℝ) * (Fintype.card O : ℝ) * 2 * (J : ℝ) *
          (8 * √(2 * (M : ℝ)) * (2 * ((p : ℝ) + 1) * N + 1))) ^ N := by
          simp only [mul_pow]
          ring
      _ ≤ (Θ ^ 4) ^ p * (Θ ^ 15) ^ N := by
          gcongr
      _ = Θ ^ (4 * p + 15 * N) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hfinal : ∑ N ∈ Finset.Icc 1 Nmax,
      ((Fintype.card O : ℝ) ^ p * (Fintype.card O : ℝ) ^ N * (Fintype.card O : ℝ) ^ N * 2 ^ N * (J : ℝ) ^ N) *
        bnd N ≤ Real.exp (-((D + 5) * Θ)) := by
    have e1 : Real.exp (-((D + 5) * Θ)) = Real.exp Θ * Real.exp (-((D + 6) * Θ)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [hbnd]
    ring
  refine le_trans (measure_mono (t := X ⁻¹' ⋃ N ∈ Finset.Icc 1 Nmax, ⋃ d : I N, T N d) fun ω hω => hsub ω hω) ?_
  refine (Measure.le_map_apply hXm.aemeasurable _).trans ?_
  rw [hlaw]
  exact hU.trans (ENNReal.ofReal_le_ofReal hfinal)

end QD.M8Jacobian
