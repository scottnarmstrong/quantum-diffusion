module

public import QD.Statements.M2.M2Mesh
public import QD.Statements.M1.M1NormsClaim
public import QD.Statements.M1.EnergyFormClaim
public import QD.Lib.RelNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 6.15: choice of the horizon

(5.31) applied to `D(s')` and to `D(s) - D(s')`, the mean value inequality, and the triangle inequality.
-/

public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M2Mesh

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The least point of the mesh after `s` lies in the mesh, after `s`, and before every such point. -/
private lemma nextHorizon_spec {𝒩 : Finset ℝ} {s u : ℝ} (hu : u ∈ 𝒩) (hsu : s ≤ u) :
    (nextHorizon 𝒩 s ∈ 𝒩 ∧ s ≤ nextHorizon 𝒩 s) ∧ ∀ v ∈ 𝒩, s ≤ v → nextHorizon 𝒩 s ≤ v := by
  have hfin : {t | t ∈ 𝒩 ∧ s ≤ t}.Finite := 𝒩.finite_toSet.subset fun t ht => ht.1
  have hne : {t | t ∈ 𝒩 ∧ s ≤ t}.Nonempty := ⟨u, hu, hsu⟩
  exact ⟨hne.csInf_mem hfin, fun v hv hsv => csInf_le hfin.bddBelow ⟨hv, hsv⟩⟩

/-- The mean value inequality in operator norm, for a matrix path differentiable entrywise. -/
private lemma norm_sub_le_of_entries {D D' : ℝ → Matrix σ σ ℂ} {s t K : ℝ} (hst : s ≤ t)
    (hD : ∀ x ∈ Set.Icc s t,
      HasDerivWithinAt (fun r => (D r : σ → σ → ℂ)) (D' x : σ → σ → ℂ) (Set.Icc s t) x)
    (hK : ∀ x ∈ Set.Icc s t, ‖D' x‖ ≤ K) : ‖D s - D t‖ ≤ K * (t - s) := by
  let L : (σ → σ → ℂ) →L[ℝ] Matrix σ σ ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).toLinearMap)
  have h : ∀ x ∈ Set.Icc s t, HasDerivWithinAt D (D' x) (Set.Icc s t) x := fun x hx =>
    L.hasFDerivAt.comp_hasDerivWithinAt x (hD x hx)
  have h1 := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le h hK (Set.right_mem_Icc.2 hst)
    (Set.left_mem_Icc.2 hst)
  rwa [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at h1

theorem proof : QD.M1NormsClaim.Stmt → QD.EnergyFormClaim.Stmt → QD.M2Mesh.Stmt := by
  intro hNorms _ cstar hcs hcs'
  obtain ⟨C, hC, hN⟩ := hNorms cstar hcs hcs'
  refine ⟨C, hC, fun n Λ hΛ c hc hdeg a δ sIn sFin ha hδ hsIn hlt hsFin hpos 𝒩 h𝒩 s hs1 hs2 D D' β K hβ hK hD hD' => ?_⟩
  obtain ⟨-, hmem, hmeet⟩ := h𝒩
  obtain ⟨⟨ht𝒩, hst⟩, hmin⟩ := nextHorizon_spec hmem hs2
  have htF : nextHorizon 𝒩 s ≤ sFin := hmin _ hmem hs2
  have htδ : nextHorizon 𝒩 s ≤ s + δ := by
    rcases le_or_gt s (sFin - δ) with h | h
    · obtain ⟨u, hu, hsu, hud⟩ := hmeet s hs1 h
      exact (hmin u hu hsu).trans hud
    · linarith
  set t := nextHorizon 𝒩 s with ht
  have hsmem : s ∈ Set.Icc s t := Set.left_mem_Icc.2 hst
  have htmem : t ∈ Set.Icc s t := Set.right_mem_Icc.2 hst
  have hdiff : ‖D s - D t‖ ≤ K * δ :=
    (norm_sub_le_of_entries hst hD hD').trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  refine ⟨htδ, fun hzero hrel => ?_, fun hop => ?_⟩
  · have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hCn : 0 ≤ C * (n : ℝ) ^ 2 := mul_nonneg hC.le hn2
    have hA : β ≤ (1 + C * n ^ 2 * δ) * β := le_mul_of_one_le_left hβ (le_add_of_nonneg_right (mul_nonneg hCn hδ.le))
    have hB : 0 ≤ (1 + C * n ^ 2) * K * δ := mul_nonneg (mul_nonneg (by linarith) hK) hδ.le
    rcases hst.eq_or_lt with h | h
    · rw [← h] at hrel
      exact hrel.trans (ENNReal.ofReal_le_ofReal (by linarith))
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · obtain ⟨b, hb⟩ := hΛ
      have hempty : IsEmpty Λ := by
        refine ⟨fun x => ?_⟩
        have hx : (x : Fin 3 → ℤ) ∈ box (fun i => b i + 1) (fun i => b i + n) := by
          have h : Λ = box (fun i => b i + 1) (fun i => b i + n) := hb
          exact h ▸ x.2
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
        have h3 : b 0 + 1 ≤ b 0 + (n : ℤ) := (h1 0).trans (h2 0)
        omega
      refine le_trans (sInf_le (a := 0) ?_) zero_le
      intro f w
      simp [dotProduct]
    obtain ⟨b, hb⟩ := hΛ
    have hbox := hN Λ (fun i => b i + 1) (fun i => b i + n) n (fun i => by
        change b i + 1 ≤ b i + n
        omega) hb (fun i => le_of_eq (by simp only [boxSide]; ring)) c hc hdeg a (1 - s) (1 - t) ha (by linarith)
      (by linarith) (by linarith)
    obtain ⟨-, -, hY, -⟩ := hbox
    have hZt := hzero t htmem
    have hZs := hzero s hsmem
    have hZd : HasZeroSums (D s - D t) := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.sub_mulVec, hZs.1, hZt.1, sub_zero]
      · rw [Matrix.vecMul_sub, hZs.2, hZt.2, sub_zero]
    have h1 := (hY (D t) hZt).2.trans (mul_le_mul_right hrel _)
    have h2 := (hY (D s - D t) hZd).1
    have hτ : 1 - s - (1 - t) ≤ δ := by linarith
    have e1 : ENNReal.ofReal (1 + C * n ^ 2 * (1 - s - (1 - t))) * ENNReal.ofReal β ≤
        ENNReal.ofReal ((1 + C * n ^ 2 * δ) * β) := by
      rw [← ENNReal.ofReal_mul (add_nonneg zero_le_one (mul_nonneg hCn (by linarith)))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hτ hCn) 1) hβ)
    have e2 : (1 + C * (1 - s) * n ^ 2) * matOpNorm (D s - D t) ≤ (1 + C * n ^ 2) * K * δ := by
      have h3 : C * (1 - s) * (n : ℝ) ^ 2 ≤ C * n ^ 2 := by
        have h4 : C * (n : ℝ) ^ 2 * (1 - s) ≤ C * n ^ 2 := mul_le_of_le_one_right hCn (by linarith [hsIn.trans hs1])
        linear_combination h4
      rw [mul_assoc (1 + C * n ^ 2)]
      exact mul_le_mul (add_le_add_right h3 1) hdiff (norm_nonneg (D s - D t)) (by linarith)
    have e : D s = D t + (D s - D t) := by abel
    nth_rewrite 1 [e]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hCn hδ.le)) hβ) hB]
    exact add_le_add (h1.trans e1) (h2.trans (ENNReal.ofReal_le_ofReal e2))
  · change ‖D s‖ ≤ β + K * δ
    have h1 : ‖D t‖ ≤ β := hop
    have h2 := norm_le_norm_add_norm_sub' (D s) (D t)
    linarith

end QD.M2Mesh
