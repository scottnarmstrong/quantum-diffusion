module

public import QD.Proofs.PResponse.GoodFacts
public import QD.Proofs.PResponse.Large
public import QD.Proofs.PResponse.CoeffNorm
public import QD.Defs.M6.Initial

/-!
# Proposition 17.1: the remaining clauses of `inner_bound` at the chosen constants (proof of Proposition 17.1)

* `ker_fact`: the walk kernel at the triples is at most `k = 256/(4 - A²) + 1/2` (`kernel_fact`), with `w = J^ν r^{-2}` small.
* `prob_fact`: the failure sum is at most `C_D r^{-D}` for `D₀ ≥ (D + 30 + |k|)/4`.
* `setup_fact`: the initial setup of Proposition 11.1.
* `lip_bound`: the Lipschitz constant of Proposition 16.2 at the coefficients is at most `C_L J^{νN}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The kernel at a triple.** -/
theorem ker_fact {J r ν E Am Aκ : ℝ} (hJ : 2 ≤ J) (hr : 0 < r) (hA : Aκ < 2) (hE : |E| ≤ Am)
    (hw1 : J ^ ν * r ^ (-2 : ℝ) ≤ Aκ - Am) (hw2 : J ^ ν * r ^ (-2 : ℝ) ≤ 1)
    (hw3 : J ^ ν * r ^ (-2 : ℝ) ≤ √((4 - Aκ ^ 2) / 64))
    (hw4 : 16 * (J ^ ν * r ^ (-2 : ℝ) / (2 * √((4 - Aκ ^ 2) / 64))) * J ^ (2 : ℝ) * (256 / (4 - Aκ ^ 2)) ≤ 1 / 2)
    (cf : Cond) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (t : ℝ × ℝ × ℝ)
    (ht : IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) :
    ‖walkKernel (walkMatrix cf Λ) (timeOf J) (scStieltjes (up₁ t)) (scStieltjes (up₂ t))‖ ≤ 256 / (4 - Aκ ^ 2) + 1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := triple_bounds ht
  have hJ0 : 0 < J := by linarith
  have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  have hJν : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ0 _
  have hη0 : 0 < t.2.2 := by
    have : 0 < r ^ 2 * t.2.2 := hJν.trans_le h2
    exact pos_of_mul_pos_right this (by positivity)
  have hηw : t.2.2 ≤ J ^ ν * r ^ (-2 : ℝ) := by
    rw [hr2, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h3
  have hd1 : |t.1 - E| ≤ J ^ ν * r ^ (-2 : ℝ) := by linarith [abs_nonneg (t.2.1 - E)]
  have hd2 : |t.2.1 - E| ≤ J ^ ν * r ^ (-2 : ℝ) := by linarith [abs_nonneg (t.1 - E)]
  have ha1 : |t.1| ≤ Aκ := by
    have := abs_sub_abs_le_abs_sub t.1 E
    linarith
  have ha2 : |t.2.1| ≤ Aκ := by
    have := abs_sub_abs_le_abs_sub t.2.1 E
    linarith
  have hτ : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτ4 : J ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hJ0.le, Real.rpow_two]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hs : 1 / 2 ≤ timeOf J := by unfold timeOf; linarith
  have hs1 : timeOf J < 1 := by unfold timeOf; linarith
  refine kernel_fact hA ha1 ha2 hη0 (hηw.trans hw2) (hηw.trans hw3) hcf hdeg hs hs1 ?_
  have hq : 0 < √((4 - Aκ ^ 2) / 64) := by
    have : |Aκ| < 2 := abs_lt.2 ⟨by linarith [abs_nonneg t.1, abs_le.1 ha1], hA⟩
    have h4 : 0 < 4 - Aκ ^ 2 := by nlinarith [sq_abs Aκ, abs_nonneg Aκ]
    positivity
  have hk : 0 ≤ 256 / (4 - Aκ ^ 2) := by
    have : |Aκ| < 2 := abs_lt.2 ⟨by linarith [abs_nonneg t.1, abs_le.1 ha1], hA⟩
    have h4 : 0 < 4 - Aκ ^ 2 := by nlinarith [sq_abs Aκ, abs_nonneg Aκ]
    positivity
  have e : (1 - timeOf J)⁻¹ = J ^ (2 : ℝ) := by
    unfold timeOf
    rw [sub_sub_cancel, Real.rpow_neg hJ0.le, inv_inv]
  rw [e]
  refine le_trans ?_ hw4
  have hdiff : |t.1 - t.2.1| ≤ J ^ ν * r ^ (-2 : ℝ) := by
    calc |t.1 - t.2.1| = |(t.1 - E) - (t.2.1 - E)| := by ring_nf
      _ ≤ |t.1 - E| + |t.2.1 - E| := abs_sub _ _
      _ ≤ _ := h1
  gcongr

/-- **The failure sum.** -/
theorem prob_fact {r n D D₀ k CDh y : ℝ} (hr : 1 ≤ r) (hn : r ^ 4 ≤ n) (hD : 0 < D)
    (hD₀ : D + 30 + |k| ≤ 4 * D₀) (hy : y ≤ r ^ (-(D + 30 + |k|))) :
    CDh * r ^ (-D) + ((6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k) * (n ^ (-D₀) + y) ≤ (CDh + 1030) * r ^ (-D) := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := (by positivity : (0 : ℝ) < r ^ 4).trans_le hn
  have hD₀0 : 0 < D₀ := by linarith [abs_nonneg k]
  have h6 : 6 / r ^ (-10 : ℝ) = 6 * r ^ (10 : ℝ) := by rw [Real.rpow_neg hr0.le, div_inv_eq_mul]
  have hrk : r ^ k ≤ r ^ (30 + |k|) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [le_abs_self k])
  have hr10 : 1 ≤ r ^ (10 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hcube : (6 * r ^ (10 : ℝ) + 2) ^ 3 ≤ 512 * r ^ (30 + |k|) := by
    have e1 : (6 * r ^ (10 : ℝ) + 2) ^ 3 ≤ (8 * r ^ (10 : ℝ)) ^ 3 := by gcongr; linarith
    have e2 : (8 * r ^ (10 : ℝ)) ^ 3 = 512 * r ^ (30 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hr0.le]; norm_num
    have e3 : r ^ (30 : ℝ) ≤ r ^ (30 + |k|) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [abs_nonneg k])
    calc (6 * r ^ (10 : ℝ) + 2) ^ 3 ≤ (8 * r ^ (10 : ℝ)) ^ 3 := e1
      _ = 512 * r ^ (30 : ℝ) := e2
      _ ≤ 512 * r ^ (30 + |k|) := by gcongr
  have hnD : n ^ (-D₀) ≤ r ^ (-(D + 30 + |k|)) := by
    calc n ^ (-D₀) ≤ (r ^ 4) ^ (-D₀) := Real.rpow_le_rpow_of_nonpos (by positivity) hn (by linarith)
      _ = r ^ (-(4 * D₀)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; push_cast; ring_nf
      _ ≤ r ^ (-(D + 30 + |k|)) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hS : (6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k ≤ 515 * r ^ (30 + |k|) := by
    rw [h6]; linarith
  have hS0 : 0 ≤ (6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k := by positivity
  have hP : 0 ≤ r ^ (-(D + 30 + |k|)) := Real.rpow_nonneg hr0.le _
  have hn' : 0 ≤ n ^ (-D₀) := Real.rpow_nonneg hn0.le _
  have he : r ^ (30 + |k|) * r ^ (-(D + 30 + |k|)) = r ^ (-D) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hy' : n ^ (-D₀) + y ≤ 2 * r ^ (-(D + 30 + |k|)) := by linarith
  have hsum0 : 0 ≤ n ^ (-D₀) + y ∨ n ^ (-D₀) + y < 0 := le_or_gt _ _
  have key : ((6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k) * (n ^ (-D₀) + y) ≤ 1030 * r ^ (-D) := by
    calc ((6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k) * (n ^ (-D₀) + y)
        ≤ ((6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ k) * (2 * r ^ (-(D + 30 + |k|))) :=
          mul_le_mul_of_nonneg_left hy' hS0
      _ ≤ (515 * r ^ (30 + |k|)) * (2 * r ^ (-(D + 30 + |k|))) := by gcongr
      _ = 1030 * (r ^ (30 + |k|) * r ^ (-(D + 30 + |k|))) := by ring
      _ = 1030 * r ^ (-D) := by rw [he]
  clear hsum0
  linarith

/-- **The initial setup of Proposition 11.1.** -/
theorem setup_fact {ν₀ J r B : ℝ} {n M : ℕ} (hJ : 2 ≤ J) (hν₀ : 0 < ν₀) (hν₁₆ : ν₀ ≤ 10 ^ (-16 : ℝ)) (hB : 1 ≤ B)
    (h90 : J ^ (90 : ℝ) ≤ n) (hn : (n : ℝ) ≤ 2 * r ^ 4) (hr1 : 1 ≤ r) (hr : r ≤ J ^ (200 * B)) (hM : (M : ℝ) ≤ J ^ ν₀)
    (hν₀1 : J ^ ν₀ ≤ J) (hlog : Real.log 3 + 800 * B * Real.log J ≤ J ^ ν₀) : M6.IsInitialSetup ν₀ J n M := by
  refine ⟨hJ, hν₀, hν₁₆, h90, max_le hM ?_⟩
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hr4 : r ^ 4 ≤ J ^ (800 * B) := by
    calc r ^ 4 ≤ (J ^ (200 * B)) ^ 4 := by gcongr
      _ = J ^ (800 * B) := by rw [← Real.rpow_mul_natCast hJ0.le]; ring_nf
  have hJB : J ≤ J ^ (800 * B) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (800 * B) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have hsum : (n : ℝ) + M ≤ 3 * J ^ (800 * B) := by linarith
  have hpos : (0 : ℝ) < n + M := by
    have : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by norm_num)).trans h90
    positivity
  calc Real.log (n + M) ≤ Real.log (3 * J ^ (800 * B)) := Real.log_le_log hpos hsum
    _ = Real.log 3 + 800 * B * Real.log J := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hJ0 _).ne', Real.log_rpow hJ0]
    _ ≤ J ^ ν₀ := hlog

/-- **The Lipschitz bound of Proposition 16.2 at the coefficients.** -/
theorem lip_bound {C₁ : ℝ} {N : ℕ} (hC₁ : 0 ≤ C₁)
    (hdf : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ m R K : ℝ), A.IsSymm → A.PosDef → 0 < ρ → 0 < m → 0 ≤ R → 0 ≤ K →
      ∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin K f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
        (∀ ζ : ℂ, m ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
        (∀ (ζ : ℂ) ubar, m ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
        ∀ ζ ζ' : ℂ, m ≤ ζ.re → ‖ζ‖ ≤ R → m ≤ ζ'.re → ‖ζ'‖ ≤ R →
          ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤
            C₁ * (1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)) ^ N * ‖ζ' - ζ‖)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {ρ J ν vs v₀ cstar : ℝ} (hA : A.IsSymm) (hpd : A.PosDef) (hρ1 : 1 / 2 ≤ ρ)
    (hρ2 : ρ ≤ 2) (hJ : 1 ≤ J) (hν : 0 ≤ ν) (hv₀ : 0 < v₀) (hv : v₀ ≤ vs) (hc : 0 < cstar) (hAn : matOpNorm A ≤ 1 / 2)
    (hAi : matOpNorm A⁻¹ ≤ 4 / cstar) :
    ∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ 3 / 2 * J ^ ν / vs → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ 3 / 2 * J ^ ν / vs →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ C₁ * (9 + 3 / (2 * v₀) + 4 / cstar) ^ N * (J ^ ν) ^ N * ‖ζ' - ζ‖ := by
  intro f₁ hf
  have hJ0 : 0 < J := by linarith
  have hx1 : 1 ≤ J ^ ν := Real.one_le_rpow hJ hν
  have hvs : 0 < vs := hv₀.trans_le hv
  obtain ⟨Ub, h1, h2, h3⟩ := hdf A ρ (J ^ (-ν)) (3 / 2 * J ^ ν / vs) (J ^ ν) hA hpd (by linarith)
    (Real.rpow_pos_of_pos hJ0 _) (by positivity) (by positivity) f₁ hf
  refine ⟨Ub, h1, h2, fun ζ ζ' hζ hζR hζ' hζ'R y => (h3 ζ ζ' hζ hζR hζ' hζ'R y).trans ?_⟩
  have hm : (J ^ (-ν))⁻¹ = J ^ ν := by rw [Real.rpow_neg hJ0.le, inv_inv]
  have hR : 3 / 2 * J ^ ν / vs ≤ 3 / (2 * v₀) * J ^ ν := by
    rw [div_le_iff₀ hvs]
    have : 3 / (2 * v₀) * J ^ ν * vs ≥ 3 / (2 * v₀) * J ^ ν * v₀ := by gcongr
    have e : 3 / (2 * v₀) * J ^ ν * v₀ = 3 / 2 * J ^ ν := by field_simp
    linarith
  have hρi : ρ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hAn0 : 0 ≤ matOpNorm A := norm_nonneg _
  have hAi0 : 0 ≤ matOpNorm A⁻¹ := norm_nonneg _
  have hbase0 : 0 ≤ 1 + J ^ ν + (1 + 3 / 2 * J ^ ν / vs + (J ^ (-ν))⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹) := by
    have : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  have hbase : 1 + J ^ ν + (1 + 3 / 2 * J ^ ν / vs + (J ^ (-ν))⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹) ≤
      (9 + 3 / (2 * v₀) + 4 / cstar) * J ^ ν := by
    rw [hm]
    have h4 : 4 / cstar ≤ 4 / cstar * J ^ ν := le_mul_of_one_le_right (by positivity) hx1
    have h5 : (0 : ℝ) ≤ 3 / (2 * v₀) := by positivity
    nlinarith
  have e : C₁ * (9 + 3 / (2 * v₀) + 4 / cstar) ^ N * (J ^ ν) ^ N * ‖ζ' - ζ‖ =
      C₁ * ((9 + 3 / (2 * v₀) + 4 / cstar) * J ^ ν) ^ N * ‖ζ' - ζ‖ := by rw [mul_pow]; ring
  rw [e]
  gcongr

end QD.PResponse
