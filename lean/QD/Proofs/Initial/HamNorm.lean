module

public import QD.Proofs.Initial.HamVar
public import QD.Statements.M2.M2NetsClaim
public import QD.Lib.BlockRunScalar
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.RangeOne
public import QD.Lib.InputNorm
public import QD.Lib.OpNormBilin

/-!
# Proposition 10.3, Step 3: the Hamiltonian bound

"The Hamiltonian bound holds with half its right side except on an event of probability at most `Cn³e^{-cM}`. Indeed, on each
nonzero block take fixed `1/4`-nets of the two unit spheres, with at most `e^{CM}` pairs. Each scalar test has bracket at most
`C/M` over `[0,1]`. Apply (10.22) at a large fixed threshold and use bounded degree."

* `test_tail`: the real and imaginary parts of a scalar test `u^*(H_s)_{xy}u'` are real Itô integrals of constants
  (`QD.Lib.ItoTools.isItoIntegral_const`) with bracket density at most `1/M` (`sum_normSq_blockTest`), so by `M6MaximumClaim`
  (`QD.Lib.BlockRun.scalar_maximal`) they reach `6` on `[0, 1]` with probability at most `2e^{-18M}`.
* `block_le_of_net`: tests below `6` on a `1/4`-net give `‖(H_s)_{xy}‖ ≤ 24` (`M2NetsClaim` (c)).
* `ham_norm_bound`: `sup_{s ≤ 1} ‖H_s‖ ≤ 648` (range one, `QD.Lib.InputNorm.matOpNorm_le_of_rangeOne`) except with
  probability at most `4 |Λ|² e^{-3M}` (`M2NetsClaim` (a): at most `9^{2M}` net points).
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix NNReal ENNReal

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The scalar test of the block `(x, y)` of the input at time `s` is the combination of the coordinates. -/
lemma test_hermitianBM {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)
    (x y : Λ) (u u' : Fin M → ℂ) (ℓ : ℂ →ₗ[ℝ] ℝ) :
    ℓ (star u ⬝ᵥ (block (hermitianBM S W s ω) x y *ᵥ u')) =
      ∑ ι : CubeDirection Λ M, W ι.toLattice s ω * ℓ (blockTest S x y u u' ι) := by
  rw [hermitianBM, test_sum_direction, map_sum]
  refine sum_congr rfl fun ι _ => ?_
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

/-- **One scalar test.** A real part (`ℓ = Re`) or imaginary part (`ℓ = Im`) of `u^*(H_s)_{xy}u'`, `‖u‖, ‖u'‖ ≤ 1`, reaches
`6` at some time of `[0, 1]` with probability at most `2e^{-18M}`. -/
theorem test_tail (hMax : QD.M6MaximumClaim.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (x y : Λ) {u u' : Fin M → ℂ}
    (hu : ∑ a, ‖u a‖ ^ 2 ≤ 1) (hu' : ∑ b, ‖u' b‖ ^ 2 ≤ 1) (ℓ : ℂ →ₗ[ℝ] ℝ) (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) :
    P {ω | ∃ s : ℝ≥0, s ≤ 1 ∧ 6 ≤ |ℓ (star u ⬝ᵥ (block (hermitianBM (walkMatrix c Λ) W s ω) x y *ᵥ u'))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(18 * M))) := by
  set S := walkMatrix c Λ with hSdef
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1 := fun x y hxy => by
    rw [hSdef]
    exact ite_eq_right hxy
  have hS1 : ∀ x y, S x y ≤ 1 := fun x y => by
    rw [← QD.Lib.Walk.walkMatrix_row_sum (cf := c) x]
    exact single_le_sum (fun z _ => hS x z) (mem_univ y)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set W' : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice with hW'def
  have hW' : IsBrownianFamily P ℱ W' := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨V, hV⟩ := QD.Lib.ItoTools.exists_version hW'
  set b : CubeDirection Λ M → ℝ := fun ι => ℓ (blockTest S x y u u' ι) with hb
  have hI := QD.Lib.ItoTools.isItoIntegral_const hW' hV b
  have hvar : ∑ ι, b ι ^ 2 ≤ (M : ℝ)⁻¹ := by
    calc ∑ ι, b ι ^ 2 ≤ ∑ ι : CubeDirection Λ M, ‖blockTest S x y u u' ι‖ ^ 2 := by
          refine sum_le_sum fun ι _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hℓ _) 2
      _ = S x y / M * (∑ a, ‖u a‖ ^ 2) * ∑ b, ‖u' b‖ ^ 2 := sum_normSq_blockTest c S hS hsymm hbond x y u u'
      _ ≤ 1 / M * 1 * 1 := by
          gcongr
          exact hS1 x y
      _ = (M : ℝ)⁻¹ := by ring
  have htime : timeIntegral (fun _ : ℝ≥0 => (M : ℝ)⁻¹) 0 1 = (M : ℝ)⁻¹ := by
    simp [timeIntegral]
  have hmax := QD.Lib.BlockRun.scalar_maximal hMax hW' hI (s₀ := 0) (s₁ := 1) (a := fun _ => (M : ℝ)⁻¹)
    zero_le_one intervalIntegrable_const (by rw [htime]; positivity) (ae_of_all _ fun _ _ _ _ => hvar)
    (v := 6) (by norm_num)
  rw [htime] at hmax
  have e : 2 * Real.exp (-((6 : ℝ) ^ 2 / (M : ℝ)⁻¹) / 2) = 2 * Real.exp (-(18 * M)) := by
    congr 2
    field_simp
    ring
  rw [e] at hmax
  refine le_trans (measure_mono_ae ?_) hmax
  have h0 : ∀ᵐ ω ∂P, ∀ i, W' i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hW'.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hV.eq, h0] with ω h1 h2 hω
  obtain ⟨s, hs1, hs⟩ := hω
  refine ⟨s, ⟨zero_le, hs1⟩, ?_⟩
  have eN : ∀ t, ∑ i, V i t ω • b i = ∑ i, W' i t ω * b i := fun t =>
    sum_congr rfl fun i _ => by rw [(h1 i).2 t, smul_eq_mul]
  change 6 ≤ |∑ i, V i s ω • b i - ∑ i, V i 0 ω • b i|
  rw [eN, eN]
  simp only [h2, zero_mul, sum_const_zero, sub_zero]
  rwa [test_hermitianBM] at hs

/-- **Tests on a net bound a block.** If the real and imaginary parts of `w^* Z w'` are below `6` for `w, w'` in a `1/4`-net,
then `‖Z‖ ≤ 24`. -/
lemma block_le_of_net (hNets : QD.M2NetsClaim.Stmt) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hN : IsSphereNet M (1 / 4) N) (Z : Matrix (Fin M) (Fin M) ℂ)
    (hZ : ∀ w ∈ N, ∀ w' ∈ N, |(star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))).re| < 6 ∧
      |(star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))).im| < 6) :
    matOpNorm Z ≤ 24 := by
  obtain ⟨-, hall⟩ := hNets M (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨-, hc, -, -⟩ := hall N hN
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin Z (by norm_num) fun u u' hu hu' => ?_
  refine (hc (by norm_num) Z u u' hu hu').trans ?_
  have hsup : (⨆ w : N, ⨆ w' : N, ‖star (w.1 : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w'.1 : Fin M → ℂ))‖) ≤ 12 := by
    refine Real.iSup_le (fun w => Real.iSup_le (fun w' => ?_) (by norm_num)) (by norm_num)
    obtain ⟨h1, h2⟩ := hZ w.1 w.2 w'.1 w'.2
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have e : (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2 := by norm_num
  rw [e]
  linarith

/-- A unit vector of `ℂ^M` has `∑ |u_a|² = 1`. -/
lemma sum_normSq_of_unit {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) : ∑ a, ‖(w : Fin M → ℂ) a‖ ^ 2 ≤ 1 := by
  have h := EuclideanSpace.norm_eq w
  rw [hw] at h
  have h2 : (1 : ℝ) ^ 2 = (√(∑ i, ‖w i‖ ^ 2)) ^ 2 := by rw [← h]
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h2
  rw [one_pow] at h2
  exact le_of_eq h2.symm

/-- `|Fin M|`-power count: `(9^{2M})² e^{-18M} ≤ e^{-3M}`. -/
lemma net_count_le (M : ℕ) : ((9 : ℝ) ^ (2 * M)) ^ 2 * Real.exp (-(18 * M)) ≤ Real.exp (-(3 * M)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h15 : (6561 : ℝ) ≤ Real.exp 15 := by
    have e : Real.exp 15 = Real.exp 1 ^ 15 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    calc (6561 : ℝ) ≤ 2 ^ 15 := by norm_num
      _ ≤ Real.exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) h2 15
  have e1 : ((9 : ℝ) ^ (2 * M)) ^ 2 = 6561 ^ M := by
    rw [← pow_mul, show 2 * M * 2 = 4 * M by ring, pow_mul]
    norm_num
  have e2 : Real.exp (15 * M) = Real.exp 15 ^ M := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have e3 : Real.exp (-(3 * M)) = Real.exp (15 * M) * Real.exp (-(18 * M)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e1, e3, e2]
  gcongr

/-- **Step 3, the Hamiltonian bound.** `‖H_s‖ ≤ 648` at every time `s ≤ 1`, except with probability at most
`4 |Λ|² e^{-3M}`. -/
theorem ham_norm_bound (hMax : QD.M6MaximumClaim.Stmt) (hNets : QD.M2NetsClaim.Stmt) {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) :
    P {ω | ¬ ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → matOpNorm (hermitianBM (walkMatrix c Λ) W s ω) ≤ 648} ≤
      ENNReal.ofReal (4 * (#Λ : ℝ) ^ 2 * Real.exp (-(3 * M))) := by
  obtain ⟨⟨N, hN, hcard⟩, -⟩ := hNets M (1 / 4) (by norm_num) (by norm_num)
  set S := walkMatrix c Λ with hSdef
  let A : Λ → Λ → EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) → (ℂ →ₗ[ℝ] ℝ) → Set Ω :=
    fun x y w w' ℓ => {ω | ∃ s : ℝ≥0, s ≤ 1 ∧
      6 ≤ |ℓ (star (w : Fin M → ℂ) ⬝ᵥ (block (hermitianBM S W s ω) x y *ᵥ (w' : Fin M → ℂ)))|}
  have hsub : {ω | ¬ ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → matOpNorm (hermitianBM S W s ω) ≤ 648} ⊆
      ⋃ x, ⋃ y, ⋃ w ∈ N, ⋃ w' ∈ N, (A x y w w' Complex.reLm ∪ A x y w w' Complex.imLm) := by
    intro ω hω
    by_contra hnot
    apply hω
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hnot
    have hblock : ∀ x y, matOpNorm (block (hermitianBM S W s ω) x y) ≤ 24 := by
      intro x y
      refine block_le_of_net hNets hN _ fun w hw w' hw' => ⟨?_, ?_⟩
      · have h := (hnot x y w hw w' hw').1
        simp only [A, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h
        exact h s (by exact_mod_cast hs)
      · have h := (hnot x y w hw w' hw').2
        simp only [A, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h
        exact h s (by exact_mod_cast hs)
    have hR : IsRangeOne (hermitianBM S W s ω) :=
      QD.Lib.RangeOne.isRangeOne_sum_direction S (fun ι => W ι.toLattice s ω)
    have := QD.Lib.InputNorm.matOpNorm_le_of_rangeOne hR (by norm_num) hblock
    linarith
  have hterm : ∀ x y, ∀ w ∈ N, ∀ w' ∈ N, P (A x y w w' Complex.reLm ∪ A x y w w' Complex.imLm) ≤
      ENNReal.ofReal (4 * Real.exp (-(18 * M))) := by
    intro x y w hw w' hw'
    have hu := sum_normSq_of_unit (hN.1 w hw)
    have hu' := sum_normSq_of_unit (hN.1 w' hw')
    have e : 4 * Real.exp (-(18 * M)) = 2 * Real.exp (-(18 * M)) + 2 * Real.exp (-(18 * M)) := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact test_tail hMax hW hc hdeg hM x y hu hu' Complex.reLm fun z => Complex.abs_re_le_norm z
    · exact test_tail hMax hW hc hdeg hM x y hu hu' Complex.imLm fun z => Complex.abs_im_le_norm z
  calc P {ω | ¬ ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → matOpNorm (hermitianBM S W s ω) ≤ 648}
      ≤ P (⋃ x, ⋃ y, ⋃ w ∈ N, ⋃ w' ∈ N, (A x y w w' Complex.reLm ∪ A x y w w' Complex.imLm)) := measure_mono hsub
    _ ≤ ∑ x : Λ, ∑ y : Λ, ∑ w ∈ N, ∑ w' ∈ N, ENNReal.ofReal (4 * Real.exp (-(18 * M))) := by
      refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun x _ => ?_)
      refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun y _ => ?_)
      refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun w hw => ?_)
      refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun w' hw' => ?_)
      exact hterm x y w hw w' hw'
    _ = ((#Λ * #Λ * N.card * N.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (-(18 * M))) := by
      simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    _ = ENNReal.ofReal (((#Λ * #Λ * N.card * N.card : ℕ) : ℝ) * (4 * Real.exp (-(18 * M)))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (4 * (#Λ : ℝ) ^ 2 * Real.exp (-(3 * M))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hN2 : (N.card : ℝ) * N.card ≤ ((9 : ℝ) ^ (2 * M)) ^ 2 := by
        have h9 : (1 + 2 / (1 / 4 : ℝ)) = 9 := by norm_num
        rw [h9] at hcard
        rw [sq]
        exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
      have := net_count_le M
      push_cast
      calc (#Λ : ℝ) * #Λ * N.card * N.card * (4 * Real.exp (-(18 * M)))
          = 4 * (#Λ : ℝ) ^ 2 * ((N.card : ℝ) * N.card * Real.exp (-(18 * M))) := by ring
        _ ≤ 4 * (#Λ : ℝ) ^ 2 * (((9 : ℝ) ^ (2 * M)) ^ 2 * Real.exp (-(18 * M))) := by gcongr
        _ ≤ 4 * (#Λ : ℝ) ^ 2 * Real.exp (-(3 * M)) := by gcongr

end QD.Initial
