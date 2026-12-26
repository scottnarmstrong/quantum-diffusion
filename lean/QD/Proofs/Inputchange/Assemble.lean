module

public import QD.Proofs.Inputchange.Branch
public import QD.Statements.M1.Stability
public import QD.Lib.CubeBox
public import QD.Lib.WalkKernelReal

/-!
# Proposition 12.3: the pieces of the assembly

* `pow_small_of_le`, `large_facts`, `grid_facts`, `start_facts`: the numerical conditions for `J ≥ J₀` and `‖V‖ ≤ J^{-B₀}`,
  `B₀ ≥ 10⁶(q₀ + 201)`.
* `upper_moved`, `real_moved`: at a parameter of the initial estimate the old solution is the one of the estimate
  (uniqueness, Proposition 5.1), it satisfies the strict bounds (`strict_upper`, `strict_real`), the new solution exists and
  every
  new solution is the perturbed one (`persist_upper`, `persist_real`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bulk constant `256/(4 - A²)`, `A = max(|a|, |b|)`, bounding `‖K⁺⁺‖` on `[a, b]`. -/
noncomputable def bulkConst (a b : ℝ) : ℝ := 256 / (4 - max |a| |b| ^ 2)

/-- The threshold for `J`: the factorial conditions of `Moved.changes`, `8000`, and a constant `K`. -/
noncomputable def bigJ (q₀ : ℕ) (K : ℝ) : ℝ :=
  max 8000 (max (24 * ((2 * (q₀ + 1)).factorial : ℝ)) (max (24 * ((200).factorial : ℝ) * 2 ^ 200) K))

lemma pow_small_of_le {J B K x : ℝ} {k : ℕ} (hJ : 1 ≤ J) (hx0 : 0 ≤ x) (hx : x ≤ J ^ (-B)) (hK : K ≤ J)
    (hk : (k : ℝ) + 101 ≤ B) : K * J ^ k * x ≤ J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  calc K * J ^ k * x ≤ J * J ^ k * J ^ (-B) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) hx hx0 (by positivity)
    _ = J ^ ((k : ℝ) + 1 - B) := by
        rw [Real.rpow_sub hJ0, Real.rpow_add hJ0, Real.rpow_natCast, Real.rpow_one, Real.rpow_neg hJ0.le]
        ring
    _ ≤ J ^ (-100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)

/-- **The numbers for `J ≥ J₀` and `‖V‖ ≤ J^{-B₀}`.** -/
lemma large_facts {q₀ : ℕ} {K J B₀ x : ℝ} (hJ : bigJ q₀ K ≤ J) (hB₀ : (10 : ℝ) ^ (6 : ℕ) * ((q₀ : ℝ) + 201) ≤ B₀)
    (hx0 : 0 ≤ x) (hx : x ≤ J ^ (-B₀)) :
    8000 ≤ J ∧ 24 * ((2 * (q₀ + 1)).factorial : ℝ) ≤ J ∧ 24 * ((200).factorial : ℝ) * 2 ^ 200 ≤ J ∧ K ≤ J ∧
      27 * x * J ^ 100 ≤ 1 ∧ x * J ^ (2000 + 18 * (q₀ + 1)) ≤ 1 ∧
      (∀ K' : ℝ, K' ≤ J → K' * J ^ 227 * x ≤ J ^ (-100 : ℝ)) ∧
      (∀ K' : ℝ, K' ≤ J → K' * J ^ 215 * x ≤ J ^ (-100 : ℝ)) := by
  have h1 : 8000 ≤ J := (le_max_left _ _).trans hJ
  have h2 : 24 * ((2 * (q₀ + 1)).factorial : ℝ) ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have h3 : 24 * ((200).factorial : ℝ) * 2 ^ 200 ≤ J :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  have h4 : K ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  have hJ1 : 1 ≤ J := by linarith
  have hJm : J ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hq : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg q₀
  have hB : ∀ k : ℕ, k ≤ 2000 + 18 * (q₀ + 1) → (k : ℝ) + 101 ≤ B₀ := fun k hk => by
    have : (k : ℝ) ≤ 2000 + 18 * ((q₀ : ℝ) + 1) := by exact_mod_cast hk
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_, fun K' hK' => pow_small_of_le hJ1 hx0 hx hK' (hB 227 (by omega)),
    fun K' hK' => pow_small_of_le hJ1 hx0 hx hK' (hB 215 (by omega))⟩
  · have := pow_small_of_le (K := 27) (k := 100) hJ1 hx0 hx (by linarith) (hB 100 (by omega))
    linarith [show 27 * x * J ^ 100 = 27 * J ^ 100 * x by ring]
  · have := pow_small_of_le (K := 1) (k := 2000 + 18 * (q₀ + 1)) hJ1 hx0 hx (by linarith) (hB _ le_rfl)
    linarith [show x * J ^ (2000 + 18 * (q₀ + 1)) = 1 * J ^ (2000 + 18 * (q₀ + 1)) * x by ring]

lemma exp_le_two {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
  calc Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 ht
    _ ≤ 1 / (1 - 1 / 2) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 2 := by norm_num

/-- The grid conditions of `opp_bound` and `real_clause` from `diam 𝒢 ≤ C_grid J` and `2C_grid ≤ J`. -/
lemma grid_facts {J Cgrid : ℝ} {d : ℕ} (hJ : 1 ≤ J) (hC : 2 * Cgrid ≤ J) (hd : (d : ℝ) ≤ Cgrid * J) :
    Real.exp (2 * ((J ^ 9)⁻¹ / 2) * d) ≤ 2 ∧ Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 := hJ
  have h9 : (J ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  refine ⟨exp_le_two ?_, exp_le_two (by linarith)⟩
  rw [show 2 * ((J ^ 9)⁻¹ / 2) * (d : ℝ) = d / J ^ 9 by ring, div_le_iff₀ (by positivity)]
  have h1 : Cgrid * J ≤ J / 2 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
  have h2 : J ^ 2 ≤ J ^ 9 := pow_le_pow_right₀ hJ1 (by norm_num)
  nlinarith

/-- The numerical conditions at the start. -/
lemma start_facts {ν₀ J μ CA : ℝ} (hJ : 4 ≤ J) (hμ : μ ≤ 1 / 8) (hCA : 8 * CA ≤ J) (hR1 : 1 ≤ J ^ ν₀)
    (hRJ : J ^ ν₀ ≤ J / 2) : StartNumbers J ν₀ μ CA := by
  refine ⟨hJ, hμ, ?_, hR1, hRJ⟩
  have hJ0 : 0 < J := by linarith
  rw [tauOf_eq hJ0, inv_mul_le_iff₀ (by positivity)]
  nlinarith

lemma timeOf_ge_half {J : ℝ} (hJ : 2 ≤ J) : 1 / 2 ≤ timeOf J := by
  have hJ0 : 0 < J := by linarith
  have h := one_sub_timeOf J
  rw [tauOf_eq hJ0] at h
  have : (J ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma bulk_facts {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {E : ℝ} (hE : E ∈ Set.Icc a b) :
    |E| ≤ max |a| |b| ∧ max |a| |b| < 2 :=
  ⟨abs_le_max_abs_abs hE.1 hE.2, max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)⟩

/-- **At an upper parameter of the initial estimate**: strict bounds, persistence and closeness. -/
theorem upper_moved (hStab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {c : Cond}
    (hcs : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {J : ℝ} (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {Cpr ν₀ Cemp q₀ μ : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ}
    {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 U H)
    (hN : StartNumbers J ν₀ μ (bulkConst a b)) (hVh : V.IsHermitian) (hVr : IsRangeOne V)
    (hV : ‖V‖ * J ^ 100 ≤ 1) {z : ℂ} (hz : z ∈ U) (him : 0 < z.im) (him1 : z.im ≤ 1) (hre : z.re ∈ Set.Icc a b) :
    (∃ g' : Λ → ℂ, IsUpperSolution (H + V) (walkMatrix c Λ) (timeOf J) z g') ∧
      ∀ g g' : Λ → ℂ, IsUpperSolution H (walkMatrix c Λ) (timeOf J) z g →
        IsUpperSolution (H + V) (walkMatrix c Λ) (timeOf J) z g' →
        Strict H (walkMatrix c Λ) J z g ∧ Moved H V (walkMatrix c Λ) J z g g' := by
  have hJ0 : 0 < J := by linarith
  have hs0 : 0 ≤ timeOf J := by linarith [timeOf_ge_half (J := J) (by linarith)]
  have hbox := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hH : H.IsHermitian := hI.1
  obtain ⟨u₁, -, -⟩ := hStab cstar hc0 hc Λ hbox c hcs hdeg M hM H hH (timeOf J) hs0 (timeOf_le_one J hJ0)
  obtain ⟨u₂, -, -⟩ :=
    hStab cstar hc0 hc Λ hbox c hcs hdeg M hM (H + V) (hH.add hVh) (timeOf J) hs0 (timeOf_le_one J hJ0)
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  have hS : WalkFacts (walkMatrix c Λ) := walkFacts_walkMatrix hcf hdeg
  obtain ⟨hA1, hA2⟩ := bulk_facts ha hab hb hre
  have hK := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA2 hA1 him him1 hcf hdeg
    (timeOf_ge_half (by linarith)) (timeOf_le_one J hJ0)
  obtain ⟨gU, hsol, -⟩ := hI.2.2
  have st := strict_upper (Nat.one_le_iff_ne_zero.2 hM.ne') hS hI hN hz hK
    (fun g₁ g₂ h₁ h₂ => (u₁ z him).unique h₁ h₂) (hsol z hz)
  obtain ⟨hex, hmv⟩ := persist_upper hM st him hS hJ hcard hVh hVr hV
    (fun g₁ g₂ h₁ h₂ => (u₂ z him).unique h₁ h₂)
  refine ⟨hex, fun g g' hg hg' => ?_⟩
  obtain rfl := (u₁ z him).unique hg (hsol z hz)
  exact ⟨st, hmv g' hg'⟩

/-- **At a real energy of the initial estimate**: strict bounds, persistence, closeness, and the conjugate-pair data. -/
theorem real_moved (hStab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {c : Cond}
    (hcs : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {J : ℝ} (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {Cpr ν₀ Cemp q₀ μ : ℝ} {𝒢 : Finpartition Λ} {E : ℝ}
    {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 E H)
    (hN : StartNumbers J ν₀ μ (bulkConst a b)) (hVh : V.IsHermitian) (hVr : IsRangeOne V)
    (hV : ‖V‖ * J ^ 100 ≤ 1) (hE : E ∈ Set.Icc a b) :
    (∃ g' : Λ → ℂ, IsPositiveBranch (H + V) (walkMatrix c Λ) (timeOf J) E g') ∧
      ∀ g g' : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
        IsPositiveBranch (H + V) (walkMatrix c Λ) (timeOf J) E g' →
        Strict H (walkMatrix c Λ) J E g ∧ Moved H V (walkMatrix c Λ) J E g g' ∧
        IsUnit (1 + ((tauOf J : ℝ) : ℂ) •
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal μ ∧
        ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ := by
  have hJ0 : 0 < J := by linarith
  have hs0 : 0 ≤ timeOf J := by linarith [timeOf_ge_half (J := J) (by linarith)]
  have hτ : 0 < 1 - timeOf J := by rw [one_sub_timeOf]; exact tauOf_pos hJ0
  have hbox := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hH : H.IsHermitian := hI.1
  obtain ⟨-, -, u₁⟩ := hStab cstar hc0 hc Λ hbox c hcs hdeg M hM H hH (timeOf J) hs0 (timeOf_le_one J hJ0)
  obtain ⟨-, -, u₂⟩ :=
    hStab cstar hc0 hc Λ hbox c hcs hdeg M hM (H + V) (hH.add hVh) (timeOf J) hs0 (timeOf_le_one J hJ0)
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  have hS : WalkFacts (walkMatrix c Λ) := walkFacts_walkMatrix hcf hdeg
  obtain ⟨hA1, hA2⟩ := bulk_facts ha hab hb hE
  have hA0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hpos : 0 < 4 - max |a| |b| ^ 2 := by nlinarith
  have hK : ‖walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ bulkConst a b :=
    (QD.Lib.WalkKernelReal.norm_walkKernel_real_le hA1 hA2 hcf hdeg hs0 (timeOf_le_one J hJ0)).trans
      (div_le_div_of_nonneg_right (by norm_num) hpos.le)
  obtain ⟨g₀, hsol, -, -, -, hU, hrel, hrms, -⟩ := hI.2.2
  have hu₁ : ∀ g₁ g₂ : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g₁ →
      IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g₂ → g₁ = g₂ := fun g₁ g₂ h₁ h₂ =>
    ((u₁ hτ E g₂ h₂).1 g₁ h₁)
  have st := strict_real (Nat.one_le_iff_ne_zero.2 hM.ne') hS hI hN hK hu₁ hsol
  obtain ⟨hex, hmv⟩ := persist_real hM st hS hJ hcard hVh hVr hV
    (fun g₁ g₂ h₁ h₂ => (u₂ hτ E g₂ h₂).1 g₁ h₁)
  refine ⟨hex, fun g g' hg hg' => ?_⟩
  obtain rfl := hu₁ _ _ hg hsol
  exact ⟨st, hmv g' hg', hU, hrel, hrms⟩

end QD.Inputchange
