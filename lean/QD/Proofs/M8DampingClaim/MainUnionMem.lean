module

public import QD.Proofs.M8DampingClaim.MainUnion
public import QD.Proofs.M8DampingClaim.MainLevel
public import QD.Lib.CubeBox

/-!
# Main part of (13.21): a bad sample lies in the bad set of one term of the union

For a bad sample of the statement (stretch `[s_a, s_b)`, parameter `j`, reached time `t ∈ [s_a, s_b)`, error `i`, bound `u_*`):
* if `t = s_a`, the two upper solutions at `s_a` agree (Proposition 5.1, `branch_unique`), `b = 0`, and the bound holds with
  `+δ` (`start_bound`): no bad sample has `t = s_a`;
* if `t > s_a`, `u_* ≥ 0` (the errors are nonnegative, `pathErr_nonneg`), the level `v = k/K` of `exists_level` has
  `min(u_*, 1) ≤ v ≤ u_* + 1/K`, and with `1/K ≤ δ/2` the sample is bad at the level `v` with the margin `δ/2`
  (`not_le_of_level`, `mem_stretchBad_of_bad`).

**Names.** `isBox_of_cube`, `displacementError_nonneg`, `param_im`, `eta_nonneg`, `pathErr_nonneg`, `mem_Icc_of_correctionTime`,
`start_bound`, `not_le_of_level`, `mem_stretchBad_of_bad`.
-/

@[expose] public section

open scoped Matrix NNReal ComplexConjugate

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A nonempty cube is a box (`QD.Lib.CubeBox.isBox_of_isCubeOfSide`; a nonempty cube has positive side). -/
lemma isBox_of_cube [Nonempty Λ] {n : ℕ} (h : IsCubeOfSide Λ n) : IsBox Λ := by
  refine QD.Lib.CubeBox.isBox_of_isCubeOfSide h (Nat.pos_of_ne_zero fun hn => ?_)
  have hc := QD.Lib.PersistShared.card_cube h
  rw [hn] at hc
  exact Finset.card_ne_zero.2 (Finset.nonempty_coe_sort.1 inferInstance) (by simpa using hc)

lemma displacementError_nonneg {τ η : ℝ} (h : 0 ≤ τ + η) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    0 ≤ displacementError τ η i X K :=
  mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg h _) _) (norm_nonneg _)

lemma param_im (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).im = M8.eta ℓ j := by
  simp [M8.param]

lemma eta_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : ℕ) : 0 ≤ M8.eta ℓ j :=
  mul_nonneg (by positivity) (Real.rpow_nonneg hℓ _)

lemma pathErr_nonneg {S : Matrix Λ Λ ℝ} {E ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ}
    (hℓ : 0 ≤ ℓ) {t : ℝ} (ht : t ≤ 1) (i : Fin 3) (g : Λ → ℂ) : 0 ≤ pathErr S E ℓ ℓin Hhat Ytilde j i t g := by
  refine displacementError_nonneg ?_ _ _ _
  rw [param_im]
  linarith [eta_nonneg hℓ j]

/-- The correction times lie in `[0, 1]`. -/
lemma mem_Icc_of_correctionTime {ℓ ℓin s : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (h : M8.IsCorrectionTime ℓ ℓin s) :
    0 ≤ s ∧ s ≤ 1 := by
  refine ⟨(startTime_nonneg hL).trans (QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ h),
    (le_finTime (by linarith) hLℓ h).trans ?_⟩
  have : 0 ≤ ℓ ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  unfold M8.finTime
  linarith

variable {cstar : ℝ} {c : Cond}

/-- **The case `t = s_a`**: the upper solution at `s_a` is unique, `b = 0`, and the bound holds with `+δ`. -/
theorem start_bound (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E ℓ ℓin sa δ X : ℝ}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : (M8.comparisonPath ℓ ℓin Hhat Ytilde sa).IsHermitian)
    (hs0 : 0 ≤ sa) (hs1 : sa ≤ 1) (hδ : 0 < δ) {j : ℕ} {ga gt : Λ → ℂ}
    (hga : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde sa) (walkMatrix c Λ) sa (M8.param E ℓ j) ga)
    (hgt : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde sa) (walkMatrix c Λ) sa (M8.param E ℓ j) gt) (i : Fin 3) :
    pathErr (walkMatrix c Λ) E ℓ ℓin Hhat Ytilde j i sa gt ≤
      Real.exp (-(101 * ∫ t' in sa..sa, heightLength (1 - t') (M8.eta ℓ j) ^ 2)) *
          pathErr (walkMatrix c Λ) E ℓ ℓin Hhat Ytilde j i sa ga +
        (1 - Real.exp (-(101 * ∫ t' in sa..sa, heightLength (1 - t') (M8.eta ℓ j) ^ 2))) / 101 * X + δ := by
  have e : ga = gt :=
    QD.Lib.BranchRegularity.branch_unique hstab hc0 hc1 hbox hc hdeg hM hH hs0 hs1 (Or.inl hga) (Or.inl hgt)
  subst e
  rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_self, zero_div, zero_mul, add_zero]
  linarith

/-- **The bound at the level**: a violation of the statement's bound with `u_*` and `+δ` is a violation of the bound at a level
`v ≤ u_* + 1/K` with `+δ/2`, once `1/K ≤ δ/2`. -/
lemma not_le_of_level {m m₀ bb ustar v δ : ℝ} {K : ℕ} (hbb : 0 ≤ bb) (hv : v ≤ ustar + 1 / K) (hK : (1 : ℝ) / K ≤ δ / 2)
    (h : ¬ (m ≤ Real.exp (-(101 * bb)) * m₀ + (1 - Real.exp (-(101 * bb))) / 101 * (10 * ustar + 1) + δ)) :
    ¬ (m ≤ Real.exp (-(101 * bb)) * m₀ + (1 - Real.exp (-(101 * bb))) / 101 * (10 * v + 1) + δ / 2) := by
  intro h'
  apply h
  have he1 : Real.exp (-(101 * bb)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 < Real.exp (-(101 * bb)) := Real.exp_pos _
  set cc := (1 - Real.exp (-(101 * bb))) / 101 with hcc
  have hc0 : 0 ≤ cc := div_nonneg (by linarith) (by norm_num)
  have hc1 : cc ≤ 1 / 101 := by rw [hcc]; linarith
  have hK0 : (0 : ℝ) ≤ 1 / K := by positivity
  have h1 : cc * (v - ustar) ≤ cc * (1 / K) := mul_le_mul_of_nonneg_left (by linarith) hc0
  have h2 : cc * (1 / K) ≤ 1 / 101 * (1 / K) := mul_le_mul_of_nonneg_right hc1 hK0
  nlinarith

variable {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ}

/-- **A bad sample with `t > s_a` is bad at one level.** -/
theorem mem_stretchBad_of_bad {Ω : Type} {Hhat Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ}
    {ω : Ω} (hℓ : 0 ≤ ℓ) {sa sb t δ ustar : ℝ} {K : ℕ} (hK1 : 1 ≤ K) (hK : (1 : ℝ) / K ≤ δ / 2) (hb1 : sb ≤ 1) {j : ℕ}
    (hsat : sa < t) (htb : t < sb)
    (hR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t)
    (hrat : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) (M8.eta ℓ j)) {i : Fin 3} {ga gt : Λ → ℂ}
    (hga : IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) sa) (walkMatrix c Λ) sa (M8.param E ℓ j) ga)
    (hgt : IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) (walkMatrix c Λ) t (M8.param E ℓ j) gt)
    (hstar : ∀ t' : ℝ, sa ≤ t' → t' ≤ t → ∀ g' : Λ → ℂ,
      IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t') (walkMatrix c Λ) t' (M8.param E ℓ j) g' →
      ∀ i' : Fin 3, pathErr (walkMatrix c Λ) E ℓ ℓin (Hhat ω) (Ytilde ω) j i' t' g' ≤ ustar)
    (hbad : ¬ (pathErr (walkMatrix c Λ) E ℓ ℓin (Hhat ω) (Ytilde ω) j i t gt ≤
      Real.exp (-(101 * ∫ t' in sa..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2)) *
          pathErr (walkMatrix c Λ) E ℓ ℓin (Hhat ω) (Ytilde ω) j i sa ga +
        (1 - Real.exp (-(101 * ∫ t' in sa..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2))) / 101 * (10 * ustar + 1) + δ)) :
    ∃ k : ℕ, k ≤ K ∧ ω ∈ stretchBad (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sa sb j i
      ((k : ℝ) / K) (δ / 2) := by
  have hu0 : 0 ≤ ustar :=
    (pathErr_nonneg hℓ (htb.trans_le hb1).le i gt).trans (hstar t hsat.le le_rfl gt hgt i)
  obtain ⟨k, hk, hlo, hhi⟩ := exists_level hK1 hu0
  have hbb : 0 ≤ ∫ t' in sa..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2 :=
    intervalIntegral.integral_nonneg hsat.le fun u _ => sq_nonneg _
  exact ⟨k, hk, t, hsat, htb, hR, hrat, ga, gt, ustar, hga, hgt, hlo, hstar, not_le_of_level hbb hhi hK hbad⟩

end QD.M8DampingClaim
