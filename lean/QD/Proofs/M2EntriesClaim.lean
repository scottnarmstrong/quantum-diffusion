module

public import QD.Statements.M2.M2EntriesClaim
public import QD.Statements.M2.M2Maximal
public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Lib.Ito
public import QD.Lib.FamilyVarianceScalar
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Proof of `QD.M2EntriesClaim.Stmt` (claim `M2EntriesClaim`), §6.5

"For a complex scalar the prefactor is two and `𝒱(B) = ∑_ι|B_ι|²` … This is the union bound in (6.21)."

Each entry is read as a `1 × 1` matrix, so Lemma 6.6 applies with `n₁ + n₂ = 2` and `𝒱 ≤ b₁²`, `v₀ = b₁²a₁`. The event
`|I_t - I_{s₀}| > u` with `u = b₁√(2a₁(log 2N + w))` is the increasing union over `k` of `|I_t - I_{s₀}| ≥ u + 1/(k+1)`, each
bounded by Lemma 6.6 with `v₀ = b₁²a₁ + δ_k`, `δ_k = 1/(2(k+1)²(log 2N + w))` (so that `v₀ > 0`, also when `b₁a₁ = 0`),
by `2e^{-(log 2N + w)} = e^{-w}/N`. The drift moves the entry by at most `b₂a₁`. The union over the `N` entries gives `e^{-w}`.
The inputs `ItoIntegralExists` and `SupermartingaleMaximal` are not needed beyond Lemma 6.6.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M2EntriesClaim

/-- A complex number as a `1 × 1` matrix. -/
noncomputable def entry : ℂ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ where
  toFun c := Matrix.of fun _ _ => c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma norm_entry (c : ℂ) : ‖entry c‖ = ‖c‖ := by
  have e : entry c = Matrix.diagonal fun _ => c := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [e, Matrix.l2_opNorm_diagonal, pi_norm_const]

/-- The exponent: with `u² = 2VΛ'`, `(u + 1/(k+1))²/(2(V + δ_k)) ≥ Λ'` for `δ_k = 1/(2(k+1)²Λ')`. -/
lemma le_exponent {V Λ' u : ℝ} (hV : 0 ≤ V) (hΛ : 0 < Λ') (hu0 : 0 ≤ u) (hu : u ^ 2 = 2 * V * Λ') (k : ℕ) :
    Λ' ≤ (u + 1 / (k + 1)) ^ 2 / (2 * (V + 1 / (2 * (k + 1) ^ 2 * Λ'))) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hδ : 0 < 1 / (2 * (k + 1) ^ 2 * Λ') := by positivity
  rw [le_div_iff₀ (by positivity)]
  have e : Λ' * (2 * (V + 1 / (2 * (k + 1) ^ 2 * Λ'))) = 2 * V * Λ' + 1 / (k + 1) ^ 2 := by
    field_simp
  rw [e, ← hu]
  have h1 : 0 ≤ 2 * u * (1 / (k + 1)) := by positivity
  have h2 : (u + 1 / (k + 1)) ^ 2 = u ^ 2 + 2 * u * (1 / (k + 1)) + (1 / (k + 1)) ^ 2 := by ring
  rw [h2, one_div_pow]
  linarith

theorem proof : QD.M2Maximal.Stmt → QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt →
    QD.M2EntriesClaim.Stmt := by
  intro hMax _ _ Ω mΩ P ℱ κ _ W hW J _ _ X I D β hI s₀ a₁ b₁ b₂ w hb₁m hb₂m hwm hb₁0 hb₂0 hw0 hae A hA
  set N : ℕ := Fintype.card J with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set Lg : ℝ := Real.log (2 * N) with hLg
  have hLg0 : 0 < Lg := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
    linarith)
  have hΛ : ∀ ω, 0 < Lg + w ω := fun ω => by linarith [hw0 ω]
  set u : Ω → ℝ := fun ω => b₁ ω * √(2 * a₁ * (Lg + w ω)) with hu
  set V : Ω → ℝ := fun ω => b₁ ω ^ 2 * a₁ with hV
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω => mul_nonneg (hb₁0 ω) (Real.sqrt_nonneg _)
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω => mul_nonneg (sq_nonneg _) a₁.2
  have husq : ∀ ω, u ω ^ 2 = 2 * V ω * (Lg + w ω) := fun ω => by
    simp only [hu, hV]
    have h0 : 0 ≤ 2 * (a₁ : ℝ) * (Lg + w ω) := by
      have := hΛ ω
      positivity
    rw [mul_pow, Real.sq_sqrt h0]
    ring
  set uk : ℕ → Ω → ℝ := fun k ω => u ω + 1 / (k + 1) with huk
  set vk : ℕ → Ω → ℝ := fun k ω => V ω + 1 / (2 * (k + 1) ^ 2 * (Lg + w ω)) with hvk
  -- the maximal bound for one entry at one level `k`
  have hone : ∀ (j : J) (k : ℕ), P (A ∩ {ω | ENNReal.ofReal (uk k ω) ≤
      ⨆ s ∈ Set.Icc s₀ (s₀ + a₁), ‖entry (I j s ω) - entry (I j s₀ ω)‖ₑ}) ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-w ω) / N) ∂P := by
    intro j k
    have hIj := QD.Lib.Ito.isItoIntegral_linearMap (hI j) entry
    have hbm : ∀ s : ℝ≥0, Measurable[ℱ s₀] fun ω => b₁ ω ^ 2 := fun _ => hb₁m.pow_const 2
    have hvm : Measurable[ℱ s₀] (vk k) := by
      simp only [hvk, hV]
      exact ((hb₁m.pow_const 2).mul_const _).add (measurable_const.div (measurable_const.mul
        (measurable_const.add hwm)))
    have hvpos : ∀ ω, 0 < vk k ω := fun ω => by
      have := hΛ ω
      simp only [hvk]
      linarith [hV0 ω, show 0 < 1 / (2 * ((k : ℝ) + 1) ^ 2 * (Lg + w ω)) by positivity]
    have hum : Measurable[ℱ s₀] (uk k) := by
      simp only [huk, hu]
      exact (hb₁m.mul ((measurable_const.add hwm).const_mul _ |>.sqrt)).add measurable_const
    have hupos : ∀ ω, 0 < uk k ω := fun ω => by
      simp only [huk]
      linarith [hu0 ω, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hae' : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => b₁ ω ^ 2) volume s₀ (s₀ + a₁) ∧
        timeIntegral (fun _ => b₁ ω ^ 2) s₀ (s₀ + a₁) ≤ vk k ω ∧
        ∀ s, s₀ ≤ s → s ≤ s₀ + a₁ → familyVariance (fun i => entry (β j i s ω)) ≤ b₁ ω ^ 2 := by
      filter_upwards [hae] with ω hω
      refine ⟨intervalIntegrable_const, ?_, fun s hs hs' => ?_⟩
      · have e : timeIntegral (fun _ => b₁ ω ^ 2) s₀ (s₀ + a₁) = V ω := by
          simp only [timeIntegral, intervalIntegral.integral_const, NNReal.coe_add, add_sub_cancel_left,
            smul_eq_mul, hV]
          ring
        rw [e]
        simp only [hvk]
        linarith [show 0 < 1 / (2 * ((k : ℝ) + 1) ^ 2 * (Lg + w ω)) by have := hΛ ω; positivity]
      · have h1 := QD.Lib.familyVariance_scalar_le (fun i => β j i s ω)
        have h2 := ((hω j).2 s hs hs').2.1
        have h3 : ∑ i, ‖β j i s ω‖ ^ 2 ≤ b₁ ω ^ 2 := by
          have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h4
        exact h1.trans h3
    have h := hMax Ω mΩ P ℱ κ W hW (Fin 1) (Fin 1) (fun i t ω => entry (β j i t ω)) (fun t ω => entry (I j t ω))
      hIj s₀ (s₀ + a₁) (fun _ ω => b₁ ω ^ 2) (vk k) le_self_add hbm hvm hvpos hae' (uk k) hum hupos A hA
    refine h.trans (setLIntegral_mono' ((ℱ.le s₀) A hA) fun ω _ => ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-(uk k ω ^ 2) / (2 * vk k ω)) ≤ Real.exp (-(Lg + w ω)) := by
        refine Real.exp_le_exp.2 ?_
        have hle := le_exponent (hV0 ω) (hΛ ω) (hu0 ω) (husq ω) k
        rw [neg_div]
        exact neg_le_neg hle
      have e2 : Real.exp (-(Lg + w ω)) = Real.exp (-w ω) / (2 * N) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, hLg, Real.exp_log (by positivity)]
        field_simp
      simp only [Fintype.card_fin, Nat.cast_one]
      rw [e2] at hexp
      calc (1 + 1) * Real.exp (-(uk k ω ^ 2) / (2 * vk k ω)) ≤ 2 * (Real.exp (-w ω) / (2 * N)) := by
            linarith
        _ = Real.exp (-w ω) / N := by field_simp
  -- the union over the levels for one entry
  have hentry : ∀ j : J, P (A ∩ {ω | ∃ t, s₀ ≤ t ∧ t ≤ s₀ + a₁ ∧ u ω < ‖I j t ω - I j s₀ ω‖}) ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-w ω) / N) ∂P := by
    intro j
    set F : ℕ → Set Ω := fun k => A ∩ {ω | ENNReal.ofReal (uk k ω) ≤
      ⨆ s ∈ Set.Icc s₀ (s₀ + a₁), ‖entry (I j s ω) - entry (I j s₀ ω)‖ₑ} with hF
    have hmono : Monotone F := by
      intro k l hkl ω hω
      refine ⟨hω.1, le_trans (ENNReal.ofReal_le_ofReal ?_) hω.2⟩
      simp only [huk]
      have : (1 : ℝ) / (l + 1) ≤ 1 / (k + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
      linarith
    have hsub : A ∩ {ω | ∃ t, s₀ ≤ t ∧ t ≤ s₀ + a₁ ∧ u ω < ‖I j t ω - I j s₀ ω‖} ⊆ ⋃ k, F k := by
      rintro ω ⟨hωA, t, ht0, ht1, hlt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      change ω ∈ A ∩ {ω | ENNReal.ofReal (uk k ω) ≤
        ⨆ s ∈ Set.Icc s₀ (s₀ + a₁), ‖entry (I j s ω) - entry (I j s₀ ω)‖ₑ}
      refine ⟨hωA, ?_⟩
      refine le_trans ?_ (le_iSup₂_of_le (f := fun s (_ : s ∈ Set.Icc s₀ (s₀ + a₁)) =>
        ‖entry (I j s ω) - entry (I j s₀ ω)‖ₑ) t (Set.mem_Icc.2 ⟨ht0, ht1⟩) le_rfl)
      rw [← map_sub, ← ofReal_norm, norm_entry]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [huk]
      linarith
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le fun k => hone j k
  -- the drift and the union over the entries
  have hsub : A ∩ {ω | ∃ j, ∃ t, s₀ ≤ t ∧ t ≤ s₀ + a₁ ∧
      b₁ ω * √(2 * a₁ * (Real.log (2 * Fintype.card J) + w ω)) + b₂ ω * a₁ < ‖X j t ω - X j s₀ ω‖} ≤ᵐ[P]
      ⋃ j, A ∩ {ω | ∃ t, s₀ ≤ t ∧ t ≤ s₀ + a₁ ∧ u ω < ‖I j t ω - I j s₀ ω‖} := by
    filter_upwards [hae] with ω hω
    rintro ⟨hωA, j, t, ht0, ht1, hlt⟩
    refine Set.mem_iUnion.2 ⟨j, hωA, t, ht0, ht1, ?_⟩
    obtain ⟨-, hdec⟩ := hω j
    have hX := (hdec t ht0 ht1).1
    have hD : ‖timeIntegral (fun s => D j s ω) s₀ t‖ ≤ b₂ ω * a₁ := by
      have h1 : ‖timeIntegral (fun s => D j s ω) s₀ t‖ ≤ b₂ ω * |(t : ℝ) - s₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        have hst : (s₀ : ℝ) ≤ t := ht0
        rw [Set.uIoc_of_le hst] at hx
        have hx0 : 0 ≤ x := (s₀.2).trans hx.1.le
        refine ((hdec x.toNNReal ?_ ?_).2.2)
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0]
          exact hx.1.le
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0]
          exact hx.2.trans ht1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hb₂0 ω))
      have hst : (s₀ : ℝ) ≤ t := ht0
      have ht1' : (t : ℝ) ≤ s₀ + a₁ := by exact_mod_cast ht1
      rw [abs_of_nonneg (sub_nonneg.2 hst)]
      linarith
    have htri : ‖X j t ω - X j s₀ ω‖ ≤ ‖I j t ω - I j s₀ ω‖ + ‖timeIntegral (fun s => D j s ω) s₀ t‖ := by
      rw [hX]
      have e : X j s₀ ω + (I j t ω - I j s₀ ω) + timeIntegral (fun s => D j s ω) s₀ t - X j s₀ ω =
          (I j t ω - I j s₀ ω) + timeIntegral (fun s => D j s ω) s₀ t := by ring
      rw [e]
      exact norm_add_le _ _
    change b₁ ω * √(2 * a₁ * (Lg + w ω)) < _
    linarith
  refine (measure_mono_ae hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hentry j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_mono' ((ℱ.le s₀) A hA) fun ω _ => ?_
  rw [← hN, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end QD.M2EntriesClaim
