module

public import QD.Statements.M9.M9SelectionremarkClaim
public import QD.Defs.M6.Initial
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.RangeOne
public import QD.Proofs.M9Imaginary.Det
public import QD.Proofs.M9Imaginary.MinorEvent
public import QD.Proofs.M9Imaginary.Numbers
public import QD.Proofs.M9Imaginary.Uses

/-!
# Lemma 14.7: the argument at one previous length

With the correction of Lemma 14.6 (`hV2`), the continuation results for the corrected
input (`hLP`, `hTH`) and the minors of the original time-one resolvent on the sites of the correction (`minor_event`), the
decomposition of `step_two` holds outside probability `e^{-3Θ}` (`core`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.M6Path (input coords)

namespace QD.M9Imaginary

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The correction, replaced by zero when it is not Hermitian of range one. -/
noncomputable def cut (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  haveI := Classical.propDecidable (V.IsHermitian ∧ IsRangeOne V)
  if V.IsHermitian ∧ IsRangeOne V then V else 0

lemma cut_of_good {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : V.IsHermitian ∧ IsRangeOne V) : cut V = V := by
  classical
  exact ite_eq_left h

lemma cut_good (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (cut V).IsHermitian ∧ IsRangeOne (cut V) := by
  classical
  by_cases h : V.IsHermitian ∧ IsRangeOne V
  · rw [cut_of_good h]
    exact h
  · have e : cut V = 0 := ite_eq_right h
    rw [e]
    exact ⟨Matrix.isHermitian_zero, fun _ _ _ _ => rfl⟩

lemma measurable_cut_entry {α : Type*} [MeasurableSpace α] {V : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hV : ∀ p q, Measurable fun u => V u p q) (p q : Λ × Fin M) : Measurable fun u => cut (V u) p q := by
  classical
  have h1 : MeasurableSet {u | (V u).IsHermitian} := by
    have e : {u | (V u).IsHermitian} = ⋂ i, ⋂ j, {u | star (V u j i) = V u i j} := by
      ext u
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h i j => h.apply i j, fun h => Matrix.IsHermitian.ext h⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (continuous_star.measurable.comp (hV j i)) (hV i j)
  have h2 : MeasurableSet {u | IsRangeOne (V u)} := by
    have e : {u | IsRangeOne (V u)} =
        ⋂ x : Λ, ⋂ y : Λ, ⋂ _ : x ≠ y, ⋂ _ : ¬ IsNNBond x.1 y.1, ⋂ i, ⋂ j, {u | V u (x, i) (y, j) = 0} := by
      ext u
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h x y hxy hnn i j
        exact congrFun (congrFun (h x y hxy hnn) i) j
      · intro h x y hxy hnn
        ext i j
        exact h x y hxy hnn i j
    rw [e]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        hV (x, i) (y, j) (measurableSet_singleton 0)
  have e : (fun u => cut (V u) p q) =
      fun u => if u ∈ {u | (V u).IsHermitian} ∩ {u | IsRangeOne (V u)} then V u p q else 0 := by
    funext u
    by_cases h : (V u).IsHermitian ∧ IsRangeOne (V u)
    · rw [cut_of_good h]
      exact (ite_eq_left (show u ∈ {u | (V u).IsHermitian} ∩ {u | IsRangeOne (V u)} from h)).symm
    · have e : cut (V u) = 0 := ite_eq_right h
      rw [e]
      exact (ite_eq_right (show u ∉ {u | (V u).IsHermitian} ∩ {u | IsRangeOne (V u)} from h)).symm
  rw [e]
  exact Measurable.ite (h1.inter h2) (hV p q) measurable_const

/-- The corrected path `H_s - V` is an input path from `s_{J_-}` with range one there (§14.4). -/
lemma corrected_path (hR : QD.M9SelectionremarkClaim.Stmt) (S : Matrix Λ Λ ℝ) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {sJ : ℝ≥0} (hsJ : sJ ≤ 1) {V : (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hVm : ∀ p q, Measurable fun u => V u p q) (hVg : ∀ u, (V u).IsHermitian ∧ IsRangeOne (V u)) :
    IsBrownianInterval ℱ S W (fun s ω => hermitianBM S W s ω - V (coords W sJ ω)) sJ 1 ∧
      ∀ ω, IsRangeOne (hermitianBM S W sJ ω - V (coords W sJ ω)) := by
  have hm : ∀ (i : LatticeDirection M) (s t : ℝ≥0), s ≤ t → Measurable[ℱ t] (W i s) := fun i s t h =>
    (hW.2.2.2.1 i s).mono (ℱ.mono h) le_rfl
  have hcoords : Measurable[ℱ sJ] fun ω => (coords W sJ ω : CubeDirection Λ M → ℝ) :=
    @Measurable.of_eval _ _ _ (ℱ sJ) _ _ fun ι => hm ι.toLattice sJ sJ le_rfl
  have hVω : Measurable[ℱ sJ] fun ω => V (coords W sJ ω) := by
    refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ sJ) _ fun p q => ?_
    exact (hVm p q).comp hcoords
  have h := hR Λ M S Ω mΩ P ℱ W hW (fun s ω => QD.Lib.M8Stretch.isHermitian_hermitianBM S W s ω) sJ
    (fun ω => V (coords W sJ ω)) hsJ
    (fun s _ => QD.Lib.M8Stretch.measurable_hermitianBM S fun i => hm i s s le_rfl) hVω fun ω => (hVg _).1
  obtain ⟨-, hmeas, -⟩ := h
  refine ⟨⟨(hmeas sJ le_rfl hsJ).1, (hmeas sJ le_rfl hsJ).2, fun s _ _ ω => ?_⟩, fun ω => ?_⟩
  · have h2 := QD.Lib.M6Path.input_sub (M := M) S (coords W s ω) (coords W sJ ω)
    rw [← QD.Lib.M6Path.hermitianBM_eq_input, ← QD.Lib.M6Path.hermitianBM_eq_input] at h2
    change hermitianBM S W s ω - V (coords W sJ ω) = hermitianBM S W sJ ω - V (coords W sJ ω) +
      ∑ ι : CubeDirection Λ M, ((coords W s ω ι - coords W sJ ω ι : ℝ) : ℂ) • direction S ι
    rw [h2]
    abel
  · intro x y hxy hnn
    have h1 : block (hermitianBM S W sJ ω) x y = 0 :=
      QD.Lib.RangeOne.isRangeOne_sum_direction S (coords W sJ ω) x y hxy hnn
    have h2 := (hVg (coords W sJ ω)).2 x y hxy hnn
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    have h4 := congrFun (congrFun h2 i) j
    change hermitianBM S W sJ ω (x, i) (y, j) - V (coords W sJ ω) (x, i) (y, j) = 0
    change hermitianBM S W sJ ω (x, i) (y, j) = 0 at h3
    change V (coords W sJ ω) (x, i) (y, j) = 0 at h4
    rw [h3, h4, sub_zero]

/-- The sum of the six exceptional probabilities. -/
lemma sum_exceptions {Θ y : ℝ} (hΘ : 2 ≤ Θ) (hy : 4 * Θ ≤ y) :
    ENNReal.ofReal (Real.exp (-4 * Θ)) + ENNReal.ofReal (Real.exp (-y)) + ENNReal.ofReal (Real.exp (-y)) +
        ENNReal.ofReal (2 * Real.exp (-y)) + ENNReal.ofReal (Real.exp (-(300 * Θ))) +
        ENNReal.ofReal (Real.exp (-(300 * Θ))) ≤ ENNReal.ofReal (Real.exp (-3 * Θ)) := by
  have h1 : Real.exp (-y) ≤ Real.exp (-4 * Θ) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(300 * Θ)) ≤ Real.exp (-4 * Θ) := Real.exp_le_exp.2 (by linarith)
  have h3 : 7 * Real.exp (-4 * Θ) ≤ Real.exp (-3 * Θ) := by
    have h4 : (7 : ℝ) ≤ Real.exp Θ := by
      have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ Θ by linarith)
      have h6 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
      have h7 : (7 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h6
      exact h7.trans (Real.exp_le_exp.2 hΘ)
    have h8 : Real.exp (-3 * Θ) = Real.exp Θ * Real.exp (-4 * Θ) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h8]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have h9 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le h9, ← ENNReal.ofReal_add (by positivity) h9,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A natural ceiling at a large multiple. -/
lemma ceil_mul_le {y : ℝ} (hy : 0 ≤ y) : (⌈10 ^ 5 * y⌉₊ : ℝ) ≤ 10 ^ 5 * (⌈y⌉ : ℝ) := by
  have h : ⌈10 ^ 5 * y⌉₊ ≤ 10 ^ 5 * ⌈y⌉₊ := by
    refine Nat.ceil_le.2 ?_
    push_cast
    linarith [Nat.le_ceil y]
  have h1 : (⌈10 ^ 5 * y⌉₊ : ℝ) ≤ 10 ^ 5 * (⌈y⌉₊ : ℝ) := by exact_mod_cast h
  rwa [natCast_ceil_eq_intCast_ceil hy] at h1

/-- The deterministic part of `core`: the conclusion on the good event, with the numbers put in. -/
lemma det_of_good (hE : QD.ExteriorPowerFormula.Stmt) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hVH : V.IsHermitian) {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    {x ν₀ b Bs Θ : ℝ} (hx : 48 ≤ x) (hν : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 2) (hBs : 1 ≤ Bs) (hb : 10 ^ 7 * Bs < b)
    (hΘ : 0 ≤ Θ) (hQx : (2 * (2 * Θ ^ (1.05 : ℝ)) + 1) ^ 3 ≤ x) (hMx : (M : ℝ) ≤ x) {a : ℕ} (ha : 0 < a)
    (haΘ : (a : ℝ) ≤ 10 ^ 5 * ⌈Θ / Real.log (x ^ b)⌉) (h𝒜 : ((sitesOf V).card : ℝ) ≤ x ^ Bs)
    (hVn : matOpNorm V ≤ 2 * x)
    (hR₁ : ∀ p q : Λ, matOpNorm (block (matResolvent (H - V) z₁) p q) ≤ x ^ ν₀ + 1)
    (hR₂ : ∀ p q : Λ, matOpNorm (block (matResolvent (H - V) z₂) p q) ≤ x ^ ν₀ + 1)
    (hdif : ∀ p q : Λ, matOpNorm (block (matResolvent (H - V) z₂ - matResolvent (H - V) z₁) p q) ≤
      3 * (x ^ b) ^ (-(1 / 4 : ℝ)))
    (hmin : ∀ z, z = z₁ ∨ z = z₂ → ((orbOf M (sitesOf V)).card : ℝ) ≤ x ^ (Bs + 1) →
      ∀ f g : Fin a ↪ orbOf M (sitesOf V),
        ‖((matResolvent H z).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖ ≤
          (((x ^ b) ^ (0.01 : ℝ)) / x ^ (Bs + 1)) ^ a)
    (Q : Finset (Fin 3 → ℤ)) (hQ : ∀ p ∈ Q, ∀ q ∈ Q, (supDist p q : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ)) :
    ∃ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
      (Y₂.rank : ℝ) ≤ 800000 * ⌈Θ / Real.log (x ^ b)⌉ ∧ matOpNorm Y₁ ≤ (x ^ b) ^ (-0.1 : ℝ) ∧
      orbProjSet M Q * (matImPart (matResolvent H z₂) - matImPart (matResolvent H z₁)) * orbProjSet M Q = Y₁ + Y₂ := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hNb : 0 < x ^ (Bs + 1) := Real.rpow_pos_of_pos hx0 _
  have htau : 0 ≤ (x ^ b) ^ (0.01 : ℝ) := Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _
  have hxBs : x ≤ x ^ Bs := (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 hBs)
  have hsplit : x ^ (Bs + 1) = x ^ Bs * x := Real.rpow_add_one hx0.ne' _
  have horb : ((orbOf M (sitesOf V)).card : ℝ) ≤ x ^ (Bs + 1) := by
    rw [card_orbOf, Nat.cast_mul, hsplit]
    exact mul_le_mul h𝒜 hMx (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hcardt : ((orbOf M (sitesOf V)).card : ℝ) ^ a * (((x ^ b) ^ (0.01 : ℝ)) / x ^ (Bs + 1)) ^ a ≤
      ((x ^ b) ^ (0.01 : ℝ)) ^ a := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) horb a)
      (pow_nonneg (div_nonneg htau hNb.le) _)).trans_eq ?_
    rw [← mul_pow, mul_div_cancel₀ _ hNb.ne']
  set QS : Finset Λ := Finset.univ.filter fun p : Λ => p.1 ∈ Q with hQS
  have hQSc : (QS.card : ℝ) ≤ x := by
    have h1 : QS.card ≤ Q.card :=
      Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => (Finset.mem_filter.1 hp).2) Subtype.val_injective.injOn
    exact (Nat.cast_le.2 h1).trans ((card_le_of_supDist_le Q (mul_nonneg zero_le_two
      (Real.rpow_nonneg hΘ _)) hQ).trans hQx)
  have hUK : (((QS ∪ sitesOf V).card : ℕ) : ℝ) + 1 ≤ x ^ (Bs + 1) := by
    have h1 : ((QS ∪ sitesOf V).card : ℝ) ≤ QS.card + (sitesOf V).card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : 3 * x ^ Bs ≤ x ^ Bs * x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
    rw [hsplit]
    linarith
  have hR0 : 0 ≤ x ^ ν₀ + 1 := add_nonneg (Real.rpow_nonneg hx0.le _) zero_le_one
  have hd0 : 0 ≤ 3 * (x ^ b) ^ (-(1 / 4 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _)
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hrk, hn, heq⟩ := step_two hE (H := H) (V := V) hH hVH hz₁ hz₂ (sitesOf V) (QS ∪ sitesOf V)
    (ind_sitesOf V) ha (pow_nonneg (div_nonneg htau hNb.le) _) htau hVn hR0 hd0 hcardt (hmin z₁ (Or.inl rfl) horb)
    (hmin z₂ (Or.inr rfl) horb) hR₁ hR₂ hdif Q
    (fun p hp => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)) Finset.subset_union_right
  refine ⟨Y₁, Y₂, hY₁, hY₂, ?_, ?_, heq⟩
  · have h1 : (Y₂.rank : ℝ) ≤ 8 * a := by exact_mod_cast hrk
    linarith
  · set K : ℝ := (QS ∪ sitesOf V).card + 1 with hK
    have hK1 : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hCK : ((QS ∪ sitesOf V).card : ℝ) ≤ K := le_add_of_nonneg_right zero_le_one
    refine hn.trans (le_trans ?_ (small_part hx hBs hb hK1 hUK rfl hν hν1))
    have h1 : 0 ≤ 2 * x + (2 * x) ^ 2 * (x ^ b) ^ (0.01 : ℝ) :=
      add_nonneg (by linarith) (mul_nonneg (sq_nonneg _) htau)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCK hd0)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hR0)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCK hR0) h1)) 2)
      (sq_nonneg _) (mul_nonneg (by linarith) hd0)

/-- **Lemma 14.7 at one previous length `x = J_-`.** -/
lemma core (hE : QD.ExteriorPowerFormula.Stmt) (hF : QD.M5FreshClaim.Stmt) (hR : QD.M9SelectionremarkClaim.Stmt)
    {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
      ∀ Ψ : Matrix (Fin k) (Fin k) ℂ, (-matImPart Ψ).PosSemidef →
        (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
          IsUnit (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)) ∧
        ∫⁻ x, ENNReal.ofReal (varsigma (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ ^ (1 / 2 : ℝ))
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
        ENNReal.ofReal ((1 + C * σg ^ (-(1 / 2 : ℝ))) ^ k))
    (S : Matrix Λ Λ ℝ) (hS : ∀ x, 1 / 2 ≤ S x x) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {x ν₀ b Bs Θ : ℝ} (hx : 48 ≤ x) (hxC : C + 1 ≤ x) (hν : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 2) (hBs : 1 ≤ Bs)
    (hb : 10 ^ 7 * Bs < b) (hΘ : 2 ≤ Θ) (hΘx : 4 * Θ ≤ x ^ (0.00003 : ℝ))
    (hQx : (2 * (2 * Θ ^ (1.05 : ℝ)) + 1) ^ 3 ≤ x) (hM : 1 ≤ M) (hMx : (M : ℝ) ≤ x ^ ν₀)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (Init : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    {Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hVsel : Measurable Vsel)
    (hV2 : let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W (timeOf x).toNNReal ω
      P {ω | ¬ ((Vsel (H ω)).IsHermitian ∧ IsRangeOne (Vsel (H ω)) ∧
          (Init z₁ (H ω - Vsel (H ω)) ∧ Init z₂ (H ω - Vsel (H ω))) ∧
          ∃ A : Finset (Fin 3 → ℤ), (∀ p q : Λ × Fin M, Vsel (H ω) p q ≠ 0 → p.1.1 ∈ A ∧ q.1.1 ∈ A) ∧
            (A.card : ℝ) ≤ x ^ Bs ∧ matOpNorm (Vsel (H ω)) ≤ 2 * x)} ≤
        ENNReal.ofReal (Real.exp (-4 * Θ)))
    (hLP : ∀ z, z = z₁ ∨ z = z₂ → ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf x →
      ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        IsBrownianInterval ℱ S W H' sJ 1 → (∀ ω, IsRangeOne (H' sJ ω)) →
        P {ω | Init z (H' sJ ω) ∧ ¬ ∀ p q : Λ, matOpNorm (block (matResolvent (H' 1 ω) z) p q) ≤ x ^ ν₀ + 1} ≤
          ENNReal.ofReal (Real.exp (-(x ^ (0.00003 : ℝ)))))
    (hTH : ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf x → ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        IsBrownianInterval ℱ S W H' sJ 1 → (∀ ω, IsRangeOne (H' sJ ω)) →
        P {ω | (Init z₁ (H' sJ ω) ∧ Init z₂ (H' sJ ω)) ∧
            ¬ ∀ p q : Λ, matOpNorm (block (matResolvent (H' 1 ω) z₂ - matResolvent (H' 1 ω) z₁) p q) ≤
              3 * (x ^ b) ^ (-(1 / 4 : ℝ))} ≤
          ENNReal.ofReal (2 * Real.exp (-(x ^ (0.00003 : ℝ)))))
    (Q : Finset (Fin 3 → ℤ)) (hQ : ∀ p ∈ Q, ∀ q ∈ Q, (supDist p q : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ)) :
    let H₁ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W 1 ω
    P {ω | ¬ ∃ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
        (Y₂.rank : ℝ) ≤ 800000 * ⌈Θ / Real.log (x ^ b)⌉ ∧ matOpNorm Y₁ ≤ (x ^ b) ^ (-0.1 : ℝ) ∧
        orbProjSet M Q * (matImPart (matResolvent (H₁ ω) z₂) - matImPart (matResolvent (H₁ ω) z₁)) * orbProjSet M Q =
          Y₁ + Y₂} ≤
      ENNReal.ofReal (Real.exp (-3 * Θ)) := by
  intro H₁
  classical
  have : IsProbabilityMeasure P := hW.1
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx2 : x ^ (-2 : ℝ) = x⁻¹ * x⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two, sq, mul_inv]
  have htime0 : 0 ≤ timeOf x := by
    rw [timeOf]
    have := Real.rpow_le_one_of_one_le_of_nonpos hx1 (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith
  set sJ : ℝ≥0 := (timeOf x).toNNReal with hsJd
  have hsJ : (sJ : ℝ) = timeOf x := Real.coe_toNNReal _ htime0
  have hsJ1 : sJ ≤ 1 := by
    have h1 : (sJ : ℝ) ≤ 1 := by
      rw [hsJ, timeOf]
      have := Real.rpow_nonneg hx0.le (-2)
      linarith
    exact_mod_cast h1
  -- the correction as a function of the coordinates at `s_{J_-}`
  set V : (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => cut (Vsel (input S u)) with hVd
  have hVm : ∀ p q, Measurable fun u => V u p q := by
    refine measurable_cut_entry fun p q => ?_
    exact (measurable_pi_apply q).comp ((measurable_pi_apply p).comp
      (hVsel.comp (QD.Lib.M6Path.continuous_input (M := M) S).measurable))
  have hVg : ∀ u, (V u).IsHermitian ∧ IsRangeOne (V u) := fun u => cut_good _
  obtain ⟨hpath, hrange⟩ := corrected_path hR S hW hsJ1 hVm hVg
  set H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω - V (coords W sJ ω)
    with hH'
  -- the minors
  set a : ℕ := ⌈10 ^ 5 * (Θ / Real.log (x ^ b))⌉₊ with had
  have hb0 : 0 < b := by linarith [mul_le_mul_of_nonneg_left hBs (show (0 : ℝ) ≤ 10 ^ 7 by norm_num)]
  have hhs : 1 < x ^ b := Real.one_lt_rpow (by linarith) hb0
  have hlog : 0 < Real.log (x ^ b) := Real.log_pos hhs
  have hy : 0 < Θ / Real.log (x ^ b) := div_pos (by linarith) hlog
  have ha : 0 < a := Nat.ceil_pos.2 (mul_pos (by norm_num) hy)
  set t : ℝ := (((x ^ b) ^ (0.01 : ℝ)) / x ^ (Bs + 1)) ^ a with htd
  have htau : 0 < (x ^ b) ^ (0.01 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hNb : 0 < x ^ (Bs + 1) := Real.rpow_pos_of_pos hx0 _
  have ht : 0 < t := pow_pos (div_pos htau hNb) _
  have hσ : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hMx1 : (M : ℝ) ≤ x := by
    refine hMx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (show ν₀ ≤ 1 by linarith)).trans_eq (Real.rpow_one x))
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hσS : ∀ p, x ^ (-2 : ℝ) ≤ √(S p p / M) * √((1 - sJ : ℝ≥0) : ℝ) := by
    intro p
    have h1 : ((1 - sJ : ℝ≥0) : ℝ) = x⁻¹ * x⁻¹ := by
      rw [NNReal.coe_sub hsJ1, NNReal.coe_one, hsJ, timeOf, ← hx2]
      ring
    rw [h1, Real.sqrt_mul_self (inv_nonneg.2 hx0.le), hx2]
    refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (inv_nonneg.2 hx0.le)
    rw [le_div_iff₀ hM0, inv_pow, inv_mul_le_iff₀ (pow_pos hx0 2)]
    have h2 : x ^ 2 * (1 / 2) ≤ x ^ 2 * S p p := mul_le_mul_of_nonneg_left (hS p) (sq_nonneg _)
    nlinarith
  have hCx : (1 + C * (x ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ))) ^ (2 * a) ≤ (x ^ 2) ^ (2 * a) := by
    have h1 : (x ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = x := by
      rw [← Real.rpow_mul hx0.le]
      norm_num
    rw [h1]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  set E : ℂ → Set Ω := fun z => {ω | ((orbOf M (sitesOf (V (coords W sJ ω)))).card : ℝ) ≤ x ^ (Bs + 1) ∧
    ∃ f g : Fin a ↪ orbOf M (sitesOf (V (coords W sJ ω))),
      t ≤ ‖((matResolvent (input S (coords W 1 ω)) z).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖} with hEd
  have hEP : ∀ z : ℂ, 0 < z.im → P (E z) ≤ ENNReal.ofReal (Real.exp (-(300 * Θ))) := by
    intro z hz
    refine (minor_event hE hF hC hmom S hW hsJ1 hσ hσS hVm hz ht hNb.le).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCx (Real.sqrt_nonneg _))
      (pow_nonneg hNb.le _)).trans ?_
    refine minor_sum hx1 hx0 hBs hb ?_ hlog
    rw [mul_div_assoc]
    exact Nat.le_ceil _
  set Bsel : Set Ω := {ω | ¬ ((Vsel (hermitianBM S W sJ ω)).IsHermitian ∧ IsRangeOne (Vsel (hermitianBM S W sJ ω)) ∧
    (Init z₁ (hermitianBM S W sJ ω - Vsel (hermitianBM S W sJ ω)) ∧
      Init z₂ (hermitianBM S W sJ ω - Vsel (hermitianBM S W sJ ω))) ∧
    ∃ A : Finset (Fin 3 → ℤ),
      (∀ p q : Λ × Fin M, Vsel (hermitianBM S W sJ ω) p q ≠ 0 → p.1.1 ∈ A ∧ q.1.1 ∈ A) ∧
        (A.card : ℝ) ≤ x ^ Bs ∧ matOpNorm (Vsel (hermitianBM S W sJ ω)) ≤ 2 * x)} with hBsel
  set L : ℂ → Set Ω := fun z => {ω | Init z (H' sJ ω) ∧
    ¬ ∀ p q : Λ, matOpNorm (block (matResolvent (H' 1 ω) z) p q) ≤ x ^ ν₀ + 1} with hLd
  set T : Set Ω := {ω | (Init z₁ (H' sJ ω) ∧ Init z₂ (H' sJ ω)) ∧
    ¬ ∀ p q : Λ, matOpNorm (block (matResolvent (H' 1 ω) z₂ - matResolvent (H' 1 ω) z₁) p q) ≤
      3 * (x ^ b) ^ (-(1 / 4 : ℝ))} with hTd
  have hsum : P (Bsel ∪ L z₁ ∪ L z₂ ∪ T ∪ E z₁ ∪ E z₂) ≤ ENNReal.ofReal (Real.exp (-3 * Θ)) := by
    refine le_trans ?_ (sum_exceptions hΘ hΘx)
    refine (measure_union_le _ _).trans (add_le_add ?_ (hEP z₂ hz₂))
    refine (measure_union_le _ _).trans (add_le_add ?_ (hEP z₁ hz₁))
    refine (measure_union_le _ _).trans (add_le_add ?_ (hTH sJ hsJ H' hpath hrange))
    refine (measure_union_le _ _).trans (add_le_add ?_ (hLP z₂ (Or.inr rfl) sJ hsJ H' hpath hrange))
    exact (measure_union_le _ _).trans (add_le_add hV2 (hLP z₁ (Or.inl rfl) sJ hsJ H' hpath hrange))
  refine (measure_mono fun ω hω => ?_).trans hsum
  by_contra hout
  simp only [Set.mem_union, not_or] at hout
  obtain ⟨⟨⟨⟨⟨hsel, hL1⟩, hL2⟩, hT⟩, hE1⟩, hE2⟩ := hout
  apply hω
  obtain ⟨g1, g2, ⟨hI1, hI2⟩, A, hA, hAc, hAn⟩ := not_not.1 hsel
  have hVω : V (coords W sJ ω) = Vsel (hermitianBM S W sJ ω) := cut_of_good ⟨g1, g2⟩
  have hH'J : H' sJ ω = hermitianBM S W sJ ω - Vsel (hermitianBM S W sJ ω) := by
    rw [hH']
    exact congrArg _ hVω
  rw [← hH'J] at hI1 hI2
  have hb1 := not_not.1 fun h => hL1 ⟨hI1, h⟩
  have hb2 := not_not.1 fun h => hL2 ⟨hI2, h⟩
  have hd := not_not.1 fun h => hT ⟨⟨hI1, hI2⟩, h⟩
  have h𝒜c : ((sitesOf (V (coords W sJ ω))).card : ℝ) ≤ x ^ Bs := by
    refine le_trans (Nat.cast_le.2 (card_sitesOf_le (A := A) ?_)) hAc
    rw [hVω]
    exact hA
  have hVn : matOpNorm (V (coords W sJ ω)) ≤ 2 * x := by
    rw [hVω]
    exact hAn
  have haΘ : (a : ℝ) ≤ 10 ^ 5 * ⌈Θ / Real.log (x ^ b)⌉ := by
    rw [had]
    exact ceil_mul_le hy.le
  refine det_of_good hE (H := hermitianBM S W 1 ω) (V := V (coords W sJ ω))
    (QD.Lib.M8Stretch.isHermitian_hermitianBM S W 1 ω) (hVg _).1 hz₁ hz₂ hx hν hν1 hBs hb (by linarith) hQx hMx1 ha
    haΘ h𝒜c hVn hb1 hb2 hd (fun z hz horb f g => ?_) Q hQ
  have hz' : ω ∉ E z := by
    rcases hz with rfl | rfl
    exacts [hE1, hE2]
  by_contra h
  exact hz' ⟨horb, f, g, (not_le.1 h).le⟩

end QD.M9Imaginary
