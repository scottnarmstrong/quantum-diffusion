module

public import QD.Proofs.Initial.PathStep
public import QD.Proofs.Initial.PathClauses
public import QD.Proofs.Initial.PathData
public import QD.Proofs.Initial.PathBranch

/-!
# Proposition 10.3: the closed step of the continuity argument

If the branch and the stopping bounds hold before a time `t`, they hold at `t`: at `t = 0` by the start of `M6ToStopClaim`;
for
`t > 0` the continuation clause of `M6ToStopClaim` makes the branch continuous on `[0, t]`, and the bounds pass to the limit
(`QD.Initial.easyBounds_of_tendsto`, `QD.Initial.forms_of_tendsto`).
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma tendsto_approx (t : ℝ) : Tendsto (fun k : ℕ => t - t / ((k : ℝ) + 2)) atTop (𝓝 t) := by
  have h : Tendsto (fun k : ℕ => t / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h

lemma approx_mem {t : ℝ} (ht : 0 < t) (k : ℕ) : t - t / ((k : ℝ) + 2) ∈ Ico 0 t := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h1 : t / ((k : ℝ) + 2) ≤ t := div_le_self ht.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact ⟨by linarith, by linarith [div_pos ht hk]⟩

/-- **The closed step.** -/
theorem closed_step (hstab : QD.Stability.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {E η : ℝ} (hE : E ^ 2 < 4) (hη : 0 ≤ η) {z m : ℂ} (hz : z = ⟨E, η⟩)
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
    {Cpr q CH Cpos Cmom Cop : ℝ} (hCpr : 1 ≤ Cpr) (hq : 0 < q) (hCop : 16 < Cop)
    (hμ : (M : ℝ) ^ (-0.49 : ℝ) < 1 / 2) {bound : ℝ}
    (hcont : ∀ (Hr : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ 1 → (η = 0 → s₁ < 1) →
      heightLength (1 - s₁) η ≤ bound → ContinuousOn Hr (Icc 0 s₁) → Hr 0 = 0 →
      (∀ t, (Hr t).IsHermitian ∧ IsRangeOne (Hr t)) →
      (∀ t, 0 ≤ t → t < s₁ → ∃ g, BranchOf (walkMatrix c Λ) E η (Hr t) t g ∧
        M6.StoppingBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop t η z m (Hr t) g) →
      ∃ gq : ℝ → Λ → ℂ, ContinuousOn gq (Icc 0 s₁) ∧ ∀ t ∈ Icc 0 s₁, BranchOf (walkMatrix c Λ) E η (Hr t) t (gq t))
    (hstart : BranchOf (walkMatrix c Λ) E η (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 0 (fun _ => m) ∧
      M6.StoppingBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop 0 η z m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
        (fun _ => m))
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} (hHc : Continuous Hp) (hH0 : Hp 0 = 0)
    (hHerm : ∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t))
    (hsel : ∀ u, (∃ g, BranchOf (walkMatrix c Λ) E η (Hp u) u g) → BranchOf (walkMatrix c Λ) E η (Hp u) u (gp u))
    {t : ℝ≥0} (ht1 : (t : ℝ) ≤ 1) (ht : η = 0 → (t : ℝ) < 1) (hth : heightLength (1 - t) η ≤ bound)
    (hP : ∀ u < t, BranchOf (walkMatrix c Λ) E η (Hp u) u (gp u) ∧
      M6.StoppingBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u)) :
    BranchOf (walkMatrix c Λ) E η (Hp t) t (gp t) ∧
      M6.StoppingBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop t η z m (Hp t) (gp t) := by
  set S := walkMatrix c Λ with hSdef
  have hM0 : 0 < M := hM
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have huniq : ∀ (u : ℝ≥0), (u : ℝ) ≤ 1 → ∀ g₁ g₂, BranchOf S E η (Hp u) u g₁ → BranchOf S E η (Hp u) u g₂ →
      g₁ = g₂ := fun u hu g₁ g₂ h₁ h₂ =>
    branch_eq hstab hc0 hc1 hbox hc hdeg hM0 (hHerm u).1 u.2 hu hη h₁ h₂
  rcases (eq_zero_or_pos t).symm with htpos | ht0
  swap
  · -- the start
    subst ht0
    have hb0 : BranchOf S E η (Hp 0) ((0 : ℝ≥0) : ℝ) (fun _ => m) := by
      rw [hH0, NNReal.coe_zero]
      exact hstart.1
    have hb := hsel 0 ⟨_, hb0⟩
    have he : gp 0 = fun _ => m := huniq 0 (by simp) _ _ hb hb0
    refine ⟨hb, ?_⟩
    rw [he, hH0, NNReal.coe_zero]
    exact hstart.2
  -- continuation up to `t`
  have htpos' : (0 : ℝ) < t := htpos
  set Hr : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun r => Hp r.toNNReal with hHr
  have hHrc : Continuous Hr := hHc.comp continuous_real_toNNReal
  have hcoe : ∀ r : ℝ, 0 ≤ r → ((r.toNNReal : ℝ≥0) : ℝ) = r := fun r hr => Real.coe_toNNReal r hr
  obtain ⟨gq, hgqc, hgqb⟩ := hcont Hr t t.2 ht1 ht hth hHrc.continuousOn (by simp [Hr, hH0])
    (fun r => hHerm _) (fun r hr0 hrt => by
      refine ⟨gp r.toNNReal, ?_⟩
      have h := hP r.toNNReal (by rw [← NNReal.coe_lt_coe, hcoe r hr0]; exact hrt)
      rw [hcoe r hr0] at h
      exact h)
  have heq : ∀ r ∈ Icc (0 : ℝ) t, gq r = gp r.toNNReal := by
    intro r hr
    have hb : BranchOf S E η (Hp r.toNNReal) (r.toNNReal : ℝ) (gq r) := by
      rw [hcoe r hr.1]
      exact hgqb r hr
    exact huniq _ (by rw [hcoe r hr.1]; exact hr.2.trans ht1) _ _ hb (hsel _ ⟨_, hb⟩)
  have hqt : gq t = gp t := by
    rw [heq t ⟨t.2, le_rfl⟩, Real.toNNReal_coe]
  have hbt : BranchOf S E η (Hp t) t (gp t) := by
    have h := hgqb t ⟨t.2, le_rfl⟩
    rw [hqt] at h
    change BranchOf S E η (Hp (t : ℝ).toNNReal) t (gp t) at h
    rwa [Real.toNNReal_coe] at h
  refine ⟨hbt, ?_⟩
  -- the approximating times
  set rk : ℕ → ℝ := fun k => (t : ℝ) - t / ((k : ℝ) + 2) with hrk
  have hrkt : Tendsto rk atTop (𝓝 (t : ℝ)) := tendsto_approx t
  have hrkm : ∀ k, rk k ∈ Ico (0 : ℝ) t := approx_mem htpos'
  have hH : Tendsto (fun k => Hr (rk k)) atTop (𝓝 (Hp t)) := by
    have h := (hHrc.tendsto (t : ℝ)).comp hrkt
    simp only [Hr, Real.toNNReal_coe] at h
    exact h
  have hg : Tendsto (fun k => gq (rk k)) atTop (𝓝 (gp t)) := by
    rw [← hqt]
    exact (hgqc (t : ℝ) ⟨t.2, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hrkt, Eventually.of_forall fun k => Ico_subset_Icc_self (hrkm k)⟩)
  have hSBk : ∀ k, M6.StoppingBounds S Cpr q CH Cpos Cmom Cop (rk k) η z m (Hr (rk k)) (gq (rk k)) := by
    intro k
    have h := (hP (rk k).toNNReal (by rw [← NNReal.coe_lt_coe, hcoe _ (hrkm k).1]; exact (hrkm k).2)).2
    rw [hcoe _ (hrkm k).1, ← heq _ (Ico_subset_Icc_self (hrkm k))] at h
    exact h
  -- the limit
  have hu := (hbt.solves hη).1
  rw [← hz] at hu
  obtain ⟨him, hm1⟩ := m_facts (η := η) hE
  rw [← hm] at him hm1
  have hτ := tau_pos hη ht1 ht
  obtain ⟨hK1, hK2⟩ := kernels_continuousAt (Λ := Λ) hc' hdeg hE hη t.2 ht1 ht
  rw [← hm] at hK1 hK2
  have hs := hrkt
  have hh : Tendsto (fun k => heightLength (1 - rk k) η) atTop (𝓝 (heightLength (1 - t) η)) :=
    (QD.Lib.BranchRegularity.continuousAt_heightLength hτ).tendsto.comp hrkt
  have hhpos := QD.Lib.BranchRegularity.heightLength_pos hτ
  have he := easyBounds_of_tendsto hs hH hg hu (hK1.tendsto.comp hrkt) hh hhpos hPL hM (by linarith) hq hCop
    (Eventually.of_forall fun k => easy_of_stoppingBounds (hSBk k))
  have hzim : z.im = η := by rw [hz]
  have hgim : z.im = 0 → ∀ x, 0 < (gp t x).im := fun h0 =>
    (BranchOf.real hstab hc0 hc1 hbox hc hdeg hM0 (hzim ▸ h0) (hHerm t).1 t.2 hbt).1
  have hd := forms_of_tendsto hc' hdeg (M6.singletonGrid Λ) (hzim ▸ hη) him (fun h0 => hm1 (hzim ▸ h0)) hs t.2 ht1
    (fun h0 => ht (hzim ▸ h0)) hH hg hu (hK2.tendsto.comp hrkt) hgim hμ
    (fun k => ⟨(hSBk k).2.1, fun h0 => ((hSBk k).2.2.1 (hzim ▸ h0)).2⟩)
  exact ⟨he.1, hd.1, fun h0 => hd.2 (hzim ▸ h0), he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩

end QD.Initial
