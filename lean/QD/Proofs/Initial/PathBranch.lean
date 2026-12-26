module

public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.ClauseSetOpen
public import QD.Lib.TraceCalculus

/-!
# Proposition 10.3: the branch is unique and continues past a time

The branch at a time is unique (Proposition 5.1). Past a time it continues continuously: at `η > 0`
by
`QD.Lib.ClauseSetOpen.exists_continuous_upper`; at `η = 0` by the implicit function theorem
`QD.Lib.TraceCalculus.exists_solution` at the positive branch, whose Jacobian is invertible.
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch of the statements is unique. -/
lemma branch_eq (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {E η : ℝ}
    (hη : 0 ≤ η) {g₁ g₂ : Λ → ℂ}
    (h₁ : if 0 < η then IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g₁ else IsPositiveBranch H (walkMatrix c Λ) t E g₁)
    (h₂ : if 0 < η then IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g₂ else IsPositiveBranch H (walkMatrix c Λ) t E g₂) :
    g₁ = g₂ := by
  by_cases hpos : 0 < η
  · simp only [hpos, ↓reduceIte] at h₁ h₂
    exact QD.Lib.BranchRegularity.branch_unique hstab hc0 hc1 hbox hc hdeg hM hH ht0 ht1 (Or.inl h₁) (Or.inl h₂)
  · simp only [hpos, ↓reduceIte] at h₁ h₂
    have h0 : η = 0 := le_antisymm (not_lt.1 hpos) hη
    exact QD.Lib.BranchRegularity.branch_unique (z := ⟨E, η⟩) hstab hc0 hc1 hbox hc hdeg hM hH ht0 ht1
      (Or.inr ⟨h0, h₁⟩) (Or.inr ⟨h0, h₂⟩)

/-- **Continuation at `η = 0`**: near a time with a positive branch there is a continuous family of positive branches. -/
theorem exists_local_positive {S : Matrix Λ Λ ℝ} {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : Continuous Hp)
    {t : ℝ≥0} {E : ℝ} {g₀ : Λ → ℂ} (hbr : IsPositiveBranch (Hp t) S t E g₀) :
    ∃ U ∈ 𝓝 t, ∃ φ' : ℝ≥0 → Λ → ℂ, ContinuousOn φ' U ∧ ∀ x ∈ U, IsPositiveBranch (Hp x) S x E (φ' x) := by
  set p : QD.Lib.TraceCalculus.State Λ M := ((t : ℝ), Matrix.of.symm (Hp t)) with hp
  have hof : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Matrix.of (Matrix.of.symm A) = A := fun A =>
    Equiv.apply_symm_apply _ A
  obtain ⟨ht1, ⟨hu, htr⟩, hpos, hjac⟩ := hbr
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, -, hK, hF⟩ := QD.Lib.TraceCalculus.exists_solution S (E : ℂ) {p} (fun _ => g₀)
    (fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change IsUnit (shiftedArg (Matrix.of (Matrix.of.symm (Hp t))) S t (E : ℂ) g₀)
        rw [hof]
        exact hu
      · change IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp t))) S t
          (E : ℂ) g₀) (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp t))) S t (E : ℂ) g₀) * cplx S))
        rw [hof]
        exact hjac
      · funext a
        change g₀ a = siteTrace (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp t))) S t (E : ℂ) g₀) a
        rw [hof]
        exact htr a)
    (fun p' hp' ψ _ hψ _ => Eventually.of_forall fun y hy => by
      rw [Set.mem_singleton_iff.1 hy, ← Set.mem_singleton_iff.1 hp']
      exact hψ)
  set ι : ℝ≥0 → QD.Lib.TraceCalculus.State Λ M := fun u => ((u : ℝ), Matrix.of.symm (Hp u)) with hι
  have hιc : Continuous ι := NNReal.continuous_coe.prodMk (continuous_id.comp hHc)
  have hιt : ι t = p := rfl
  have hV : ι ⁻¹' U ∈ 𝓝 t := (hU.preimage hιc).mem_nhds (by rw [Set.mem_preimage, hιt]; exact hKU rfl)
  set φ' : ℝ≥0 → Λ → ℂ := fun u => φ (ι u) with hφ'
  have hφc : ContinuousOn φ' (ι ⁻¹' U) := hφ.continuousOn.comp hιc.continuousOn fun x hx => hx
  have hφt : φ' t = g₀ := hK p rfl
  have hφat : ContinuousAt φ' t := hφc.continuousAt hV
  -- the open conditions
  have hA : ∀ᶠ x in 𝓝 t, IsUnit (shiftedArg (Hp x) S x (E : ℂ) (φ' x)) := by
    have hc : ContinuousAt (fun x => shiftedArg (Hp x) S x (E : ℂ) (φ' x)) t :=
      ((QD.Lib.BranchRegularity.continuous_shiftedArg S (E : ℂ)).continuousAt).comp
        (f := fun x => (Hp x, (x : ℝ), φ' x)) (hHc.continuousAt.prodMk
          (NNReal.continuous_coe.continuousAt.prodMk hφat))
    refine hc.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (shiftedArg (Hp t) S t (E : ℂ) (φ' t))
    rw [hφt]
    exact hu
  have hP : ∀ᶠ x in 𝓝 t, ∀ a, 0 < (S *ᵥ fun y => (φ' x y).im) a := by
    refine eventually_all.2 fun a => ?_
    have hc : ContinuousAt (fun x => (S *ᵥ fun y => (φ' x y).im) a) t := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul
        ((Complex.continuous_im.continuousAt.comp ((continuous_apply y).continuousAt.comp hφat)))
    refine hc.eventually (lt_mem_nhds ?_)
    simp only [hφt]
    exact hpos a
  have h1 : ∀ᶠ x : ℝ≥0 in 𝓝 t, (x : ℝ) < 1 :=
    NNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht1)
  refine ⟨{x | x ∈ ι ⁻¹' U ∧ IsUnit (shiftedArg (Hp x) S x (E : ℂ) (φ' x)) ∧
      (∀ a, 0 < (S *ᵥ fun y => (φ' x y).im) a) ∧ (x : ℝ) < 1}, ?_, φ', ?_, ?_⟩
  · filter_upwards [hV, hA, hP, h1] with x a b c d using ⟨a, b, c, d⟩
  · exact hφc.mono fun x hx => hx.1
  · rintro x ⟨hxU, hxA, hxP, hx1⟩
    obtain ⟨-, htr', hjac', -⟩ := hF (ι x) hxU
    refine ⟨hx1, ⟨hxA, fun a => ?_⟩, hxP, ?_⟩
    · have := congrFun htr' a
      change φ' x a = siteTrace (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp x))) S x (E : ℂ) (φ' x)) a at this
      rwa [hof] at this
    · change IsUnit (1 - ((1 - (x : ℝ) : ℝ) : ℂ) • (twoRes (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp x))) S x
        (E : ℂ) (φ' x)) (shiftedResolvent (Matrix.of (Matrix.of.symm (Hp x))) S x (E : ℂ) (φ' x)) * cplx S)) at hjac'
      rwa [hof] at hjac'

/-- **Continuation past a time**, for both kinds of branch: near a time `t < 1` with a branch there is a continuous family
of branches. -/
theorem exists_local_branch (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : Continuous Hp) (hHerm : ∀ u, (Hp u).IsHermitian)
    {E η : ℝ} {t : ℝ≥0} (ht1 : (t : ℝ) < 1) {g₀ : Λ → ℂ}
    (hbr : if 0 < η then IsUpperSolution (Hp t) (walkMatrix c Λ) t ⟨E, η⟩ g₀
      else IsPositiveBranch (Hp t) (walkMatrix c Λ) t E g₀) :
    ∃ U ∈ 𝓝 t, ∃ φ' : ℝ≥0 → Λ → ℂ, ContinuousOn φ' U ∧ ∀ x ∈ U, (x : ℝ) < 1 ∧
      (if 0 < η then IsUpperSolution (Hp x) (walkMatrix c Λ) x ⟨E, η⟩ (φ' x)
        else IsPositiveBranch (Hp x) (walkMatrix c Λ) x E (φ' x)) := by
  have h1 : ∀ᶠ x : ℝ≥0 in 𝓝 t, (x : ℝ) < 1 :=
    NNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht1)
  by_cases hpos : 0 < η
  · simp only [hpos, ↓reduceIte]
    obtain ⟨g, hg, hgu, -⟩ := QD.Lib.ClauseSetOpen.exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM
      (z := ⟨E, η⟩) hpos hHc (NNReal.continuous_coe.min continuous_const) hHerm (fun x => le_min x.2 zero_le_one)
      (fun x => min_le_right _ _)
    refine ⟨{x | (x : ℝ) < 1}, h1, g, hg.continuousOn, fun x hx => ⟨hx, ?_⟩⟩
    have := hgu x
    rwa [min_eq_left (le_of_lt hx)] at this
  · simp only [hpos, ↓reduceIte] at hbr ⊢
    obtain ⟨U, hU, φ', hφ, hb⟩ := exists_local_positive hHc hbr
    refine ⟨{x | x ∈ U ∧ (x : ℝ) < 1}, inter_mem hU h1, φ', hφ.mono fun x hx => hx.1, fun x hx =>
      ⟨hx.2, hb x hx.1⟩⟩

end QD.Initial
