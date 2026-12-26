module

public import QD.Statements.M9.M9Selection
public import QD.Statements.M7.Inputchange
public import QD.Statements.M7.Propagation
public import QD.Statements.M1.Stability
public import QD.Statements.Background.GaussianIsoperimetry
public import QD.Proofs.M9Selection.Correction
public import QD.Proofs.M9Selection.Passes
public import QD.Lib.InputchangeShared
public import QD.Lib.Walk

/-!
# Lemma 14.6 (a correction supported on few sites)

Target `QD.M9Selection.Stmt`.
Inputs, in this order: Proposition 12.3, Proposition 11.1, Proposition 5.1, the Gaussian isoperimetric inequality.

Only Proposition 12.3 and the isoperimetric inequality are used. The paper takes from Proposition 11.1 the form of the initial
estimates only (Definition 10.2, a definition), and uses Proposition 5.1 for the measurability of the positive branch: here the
correction is chosen by an open condition (the `ε`-neighbourhood of the set of matrices passing the strict inequalities,
`Select.lean`), so no measurability of that set is needed. The same neighbourhood takes the place of the rounding of the retained
blocks: a countable dense subset of the admissible corrections replaces the rational matrices.

* `Gauss.lean`: `H^Λ_s = L ξ`, the Hilbert–Schmidt bound of `L`, and the isoperimetric step.
* `Truncate.lean`: discarding the blocks of norm at most `J^{-B₀}/100`.
* `Select.lean`: the measurable choice of the correction.
* `Correction.lean`: the correction supported on few sites, for abstract sets of matrices passing the inequalities.
* `Relax.lean`, `Passes.lean`: from the strict inequalities to the relaxed ones after a change bounded by `J^{-100}`.
-/

public section

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Selection

/-- The conditions "`J` sufficiently large" of the proof. -/
lemma eventually_large (C : ℝ) :
    ∀ᶠ J : ℝ in atTop, 17 ≤ J ∧ 3 * (ellOf J : ℝ) ≤ J ∧ 2 * C ≤ J ^ 10 := by
  have h1 : ∀ᶠ J : ℝ in atTop, 6 ≤ J ^ (0.4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop 6
  have h2 : ∀ᶠ J : ℝ in atTop, 2 * C ≤ J ^ 10 := (tendsto_pow_atTop (by norm_num : (10 : ℕ) ≠ 0)).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (17 : ℝ)] with J a b c
  refine ⟨c, ?_, b⟩
  have hJ0 : 0 < J := by linarith
  have hc : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := by
    unfold ellOf Numbers.cellExp
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
  have e : J ^ (0.6 : ℝ) * J ^ (0.4 : ℝ) = J := by
    rw [← Real.rpow_add hJ0, show (0.6 : ℝ) + 0.4 = 1 by norm_num, Real.rpow_one]
  have h6 : J ^ (0.6 : ℝ) * 6 ≤ J := (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg hJ0.le _)).trans_eq e
  linarith

/-- The margins of the proof. -/
lemma margins {J C ν : ℝ} (hJ : 17 ≤ J) (hC : 2 * C ≤ J ^ 10) (hν : ν ≤ 10 ^ (-16 : ℝ)) :
    0 < J ^ (-100 : ℝ) ∧ J ^ (-100 : ℝ) ≤ J ^ (-90 : ℝ) ∧ 2 * (C * J ^ (-100 : ℝ)) ≤ J ^ (-90 : ℝ) ∧
      (∀ R : ℝ, 0 ≤ R → R ≤ J ^ ν → J ^ (-100 : ℝ) / R⁻¹ ^ 2 ≤ J ^ (-90 : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have he : 0 < J ^ (-100 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have e10 : J ^ (10 : ℕ) * J ^ (-100 : ℝ) = J ^ (-90 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hJ0]
    norm_num
  refine ⟨he, Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num), ?_, fun R hR0 hR => ?_⟩
  · rw [← mul_assoc, ← e10]
    exact mul_le_mul_of_nonneg_right hC he.le
  · have h2 : R ^ 2 ≤ J := by
      refine (pow_le_pow_left₀ hR0 hR 2).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
      have h16 : (10 : ℝ) ^ (-16 : ℝ) ≤ 1 / 2 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
          (by norm_num : (-16 : ℝ) ≤ -1)).trans ?_
        rw [Real.rpow_neg_one]
        norm_num
      have := hν.trans h16
      push_cast
      linarith only [this]
    rw [inv_pow, div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_left h2 he.le).trans ?_
    have e1 : J ^ (-100 : ℝ) * J = J ^ (-99 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one J]
      rw [← Real.rpow_add hJ0]
      norm_num
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)

theorem proof : QD.Inputchange.Stmt → QD.Propagation.Stmt → QD.Stability.Stmt → QD.GaussianIsoperimetry.Stmt →
    QD.M9Selection.Stmt := by
  classical
  intro hIC _ _ hG a b ha hab hb cstar hc0 hc12
  refine ⟨1, 0, fun Cpr Cbulk hCpr _ => ?_⟩
  set qIC : ℝ → ℕ := fun Cemp =>
    if h : 0 < Cemp then Classical.choose (hIC cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp h) else 0 with hqIC
  refine ⟨10 ^ (-16 : ℝ), 1, by positivity, one_pos, fun _ _ _ => 1, fun Cemp => max (qIC Cemp : ℝ) (10 ^ 15),
    fun _ => 0, ?_⟩
  intro p hp ⟨kq, hkq⟩ _ ⟨kq0, hkq0⟩ _ hν _ Cemp hCemp hqStar hqm _
  have hCemp0 : 0 < Cemp := lt_of_lt_of_le one_pos hCemp
  obtain ⟨hν0, hν16, -, -, hq0, -⟩ := hp
  have hICq := Classical.choose_spec (hIC cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp hCemp0)
  have hkIC : Classical.choose (hIC cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp hCemp0) ≤ kq := by
    have h1 : ((qIC Cemp : ℕ) : ℝ) ≤ kq := by
      rw [← hkq]
      exact (le_max_left _ _).trans hqStar
    have h2 : qIC Cemp = Classical.choose (hIC cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp hCemp0) := by
      simp only [hqIC, dite_eq_left hCemp0]
    rw [h2] at h1
    exact_mod_cast h1
  have hk15 : (10 : ℝ) ^ 15 ≤ (kq : ℝ) := by
    rw [← hkq]
    exact (le_max_right _ _).trans hqStar
  obtain ⟨Cd₀, hCd⟩ := hICq kq hkIC (by
    have e : (10 : ℝ) ^ (-6 : ℤ) * 10 ^ 15 = 10 ^ 9 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hk15 (by positivity : (0 : ℝ) ≤ 10 ^ (-6 : ℤ))
    rw [e] at h1
    exact lt_of_lt_of_le (by norm_num) h1)
  have hqq : (10 : ℝ) ^ (13 : ℕ) * ((kq : ℝ) + 1) < kq0 := by
    rw [← hkq, ← hkq0]
    refine lt_of_le_of_lt ?_ hq0
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_max_left p.qStar p.m]
  obtain ⟨μ₀, hμ₀, hμ₀1, hrest⟩ := hCd (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) kq0 hqq
  have hB0 : (10 : ℝ) ^ (6 : ℕ) * ((kq0 : ℝ) + 201) ≤ p.B₀ := by
    rw [M9.Params.B₀, hkq0]
  have hB00 : 0 ≤ p.B₀ := le_trans (by positivity) hB0
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    refine hν16.trans_eq ?_
    rw [← Real.rpow_intCast]
    norm_num
  obtain ⟨C, J₁, -, hmain⟩ := hrest p.ν₀ hν0 hν16' p.B₀ hB0
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1 (eventually_large C)
  refine ⟨μ₀, hμ₀, hμ₀1, 1, max J₁ J₂, ?_⟩
  intro Jm hJm u hu huJ n M hset c hc1 hc2 Ω mΩ P ℱ W hW Λ hΛ 𝒢 h𝒢 Us Es hUs hUre hEs ext Jp hJp1 _ R μ σ ρ δ a'' κ R' μ' σ'
    ρ' δ' a' κ' hR1 hR'ν hRi hRR hμμ hσσ hρρ hδδ haa hκκ hρ0 hμ'0 hσ'0 hρ'0 hδ'
  obtain ⟨hJ17, hJell, hJC⟩ := hJ₂ Jm ((le_max_right _ _).trans hJm)
  have hJ0 : 0 < Jm := by linarith only [hJ17]
  have hu0 : 0 ≤ u := le_trans zero_le_one hu
  obtain ⟨he0, he90, heC, hediv⟩ := margins hJ17 hJC hν16'
  set e : ℝ := Jm ^ (-100 : ℝ) with he
  have hcf0 : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc1 x j)
  have hS0 : ∀ x y, 0 ≤ walkMatrix c Λ x y := QD.Lib.Walk.walkMatrix_nonneg hcf0 hc2
  have hS1 : ∀ x y, walkMatrix c Λ x y ≤ 1 := fun x y =>
    (Finset.single_le_sum (f := fun y => walkMatrix c Λ x y) (fun y _ => hS0 x y) (Finset.mem_univ y)).trans_eq
      (QD.Lib.Walk.walkMatrix_row_sum x)
  have hτJ : (0 : ℝ) ≤ tauOf Jm := Real.rpow_nonneg hJ0.le _
  have h1τ : 1 - timeOf Jm = tauOf Jm := by
    unfold timeOf tauOf
    ring
  have hq0' : 0 ≤ p.q₀ := by
    rw [hkq0]
    positivity
  have hprof : ∀ x y : Λ, 0 ≤ profile Cpr p.q₀ Jm x.1 y.1 := by
    intro x y
    have : 0 ≤ (supDist x.1 y.1 : ℝ) / (Cpr * p.q₀ * Jm) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (le_trans zero_le_one hCpr) hq0') hJ0.le)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hprof1 : ∀ x : Λ, profile Cpr p.q₀ Jm x.1 x.1 = 1 := by
    intro x
    simp [profile, QD.Lib.Walk.supDist_self]
  have hgrid : (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * Jm := by
    rw [one_mul]
    exact le_trans (by exact_mod_cast gridDiameter_le h𝒢) hJell
  -- the thresholds
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRR' : R + e ≤ R' := by linarith only [hRR, he90]
  have hR'0 : 0 < R' := by linarith only [hRR', he0, hR0]
  have hRi' : R'⁻¹ + e ≤ R⁻¹ := by linarith only [hRi, he90]
  have hRν : R + e ≤ Jm ^ p.ν₀ := hRR'.trans hR'ν
  have hRνi : (Jm ^ p.ν₀)⁻¹ + e ≤ R⁻¹ := by
    have := inv_anti₀ hR'0 hR'ν
    linarith only [this, hRi']
  -- the strict inequalities imply the initial estimate; Proposition 12.3 then gives the relaxed ones
  have transfer : ∀ H₁ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      H₁ ∈ {H' | Passes (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm ext Jp Us Es R μ σ ρ δ a'' κ H'} → V.IsHermitian →
      IsRangeOne V → ‖V‖ ≤ Jm ^ (-p.B₀) →
      H₁ + V ∈ {H' | Passes (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm ext Jp Us Es R' μ' σ' ρ' δ' a' κ' H'} := by
    rintro H₁ V ⟨hH, hr, hU, hE⟩ hV hVr hVn
    have key := hmain M Jm ((le_max_left _ _).trans hJm) n hset Λ hΛ c hc1 hc2 𝒢 hgrid μ₀ hμ₀ le_rfl H₁ V hV hVr hVn
    rw [← hkq0] at key
    refine ⟨hH.add hV, QD.Lib.InputchangeShared.isRangeOne_add hr hVr, fun U hUm => ?_, fun E hEm => ?_⟩
    · have hpass : UpperPasses (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm U R μ δ H₁ := hU U hUm
      obtain ⟨-, η, hη1, -, hηz, -⟩ := hUs U hUm
      have hn : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hset.2.2.2.1
      have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hn _) hη1
      have init := upper_init (ν₀ := p.ν₀) (μ₀ := μ₀) hpass hH hr hprof hR0
        (show R ≤ Jm ^ p.ν₀ by linarith only [hRν, he0]) (show μ ≤ μ₀ by linarith only [hμμ, hμ'0, he90, he0])
        (show δ ≤ 1 / 4 by linarith only [hδδ, hδ', he90, he0])
      obtain ⟨hex', hch⟩ := key.1 η hη0 U (hUs U hUm) hηz (hUre U hUm) init
      exact upper_relax hpass hη0.le hηz hτJ hprof he0 hRR' hRi' (by linarith only [hμμ, he90])
        (by linarith only [hδδ, he90]) hex' hch
    · have hpass : RealPasses (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm ext Jp E R μ σ ρ δ a'' κ H₁ := hE E hEm
      have init := real_init (ν₀ := p.ν₀) (μ₀ := μ₀) hpass hH hr hprof hR0
        (show R ≤ Jm ^ p.ν₀ by linarith only [hRν, he0]) (show μ ≤ μ₀ by linarith only [hμμ, hμ'0, he90, he0])
        (show σ ≤ μ₀ by linarith only [hσσ, hσ'0, he90, he0])
        (show ρ ≤ μ₀ by linarith only [hρρ, hρ'0, he90, he0])
        (show δ ≤ 1 / 4 by linarith only [hδδ, hδ', he90, he0])
      obtain ⟨hex', hch⟩ := key.2 E (hEs E hEm) init
      refine real_relax (C := C) hpass hJ0 hJp1 hprof hprof1 he0 hR0 hRR' hRi' (by linarith only [hμμ, he90])
        (by linarith only [hσσ, he90]) hρ0 (by linarith only [hρρ, he90]) (by linarith only [hδδ, he90])
        (by linarith only [haa, he90]) ?_ (by linarith only [hκκ, heC]) hex' fun g g' hg hg' => ?_
      · have := hediv R' hR'0.le hR'ν
        linarith only [this, haa]
      · obtain ⟨hchg, -, hu2, hre1, -, hrmsc, -, hsm, -, hcont⟩ := hch g g' hg hg'
        refine ⟨hchg, hu2, hre1, hrmsc, hsm, fun τ' h0 h1 => ?_⟩
        obtain ⟨-, u2, -, -, hF⟩ := hcont τ' h0 h1
        exact ⟨u2, hF⟩
  -- the Gaussian representation, the isoperimetric step and the measurable choice of the correction
  have hs0 : 0 < timeOf Jm := by
    have : Jm ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hJ17]) (by norm_num)
    unfold timeOf
    linarith only [this]
  have hs1 : timeOf Jm ≤ 1 := by
    unfold timeOf
    linarith only [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  change 1 / 4 < P {ω | hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω ∈
      {H' | Passes (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm ext Jp Us Es R μ σ ρ δ a'' κ H'}} →
    ∃ Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Measurable Vsel ∧
      P {ω | ¬ ((Vsel (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)).IsHermitian ∧
          IsRangeOne (Vsel (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)) ∧
          hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω -
              Vsel (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∈
            {H' | Passes (walkMatrix c Λ) 𝒢 Cpr Cemp p.q₀ Jm ext Jp Us Es R' μ' σ' ρ' δ' a' κ' H'} ∧
          ∃ A : Finset (Fin 3 → ℤ),
            (∀ x y : Λ × Fin M, Vsel (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) x y ≠ 0 →
              x.1.1 ∈ A ∧ y.1.1 ∈ A) ∧
            (A.card : ℝ) ≤ Jm ^ (4 * p.B₀ + 100) ∧
            matOpNorm (Vsel (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)) ≤ 2 * Jm)} ≤
        ENNReal.ofReal (Real.exp (-4 * u))
  intro hprob
  exact exists_correction hG hW (walkMatrix c Λ) hS0 hS1 (Real.toNNReal_pos.2 hs0) (Real.toNNReal_le_one.2 hs1)
    _ _ (fun H₁ h => ⟨h.1, h.2.1⟩) transfer hJ17 hu0 huJ hB00 hprob

end QD.M9Selection
