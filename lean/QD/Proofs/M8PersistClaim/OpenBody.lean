module

public import QD.Lib.ClauseSetOpen
public import QD.Lib.CubeBox

/-!
# Right-openness of the clauses at one parameter (§13.5)

"By continuity on each open interval these improvements preclude a first crossing." At one parameter `z_j` the clauses of the
stopping rule are strict inequalities of quantities continuous in the time, the input and the upper solution
(`QD.Lib.ClauseSetOpen.isOpen_body`), and the upper solution is continuous in the Hermitian input and the time
(`QD.Lib.ClauseSetOpen.exists_continuous_upper`, from Proposition 5.1; on the empty cube every trace field is the upper
solution).
Hence along a right-continuous Hermitian path the clauses at `z_j` stay true just after a time where they hold
(`body_eventually_right`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Hermitian inputs at times in `[0, 1)`, as pairs of an entry array and a time. -/
def HermStates (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Set ((Λ × Fin M → Λ × Fin M → ℂ) × ℝ) :=
  {p | (Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian ∧ 0 ≤ p.2 ∧ p.2 < 1}

/-- A continuous branch of upper solutions over a family of Hermitian inputs, through a given upper solution at one point. -/
lemma exists_upper_branch (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {z : ℂ} (hz : 0 < z.im) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {H : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {u : X → ℝ} (hH : Continuous H) (hu : Continuous u)
    (hHerm : ∀ x, (H x).IsHermitian) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x₀ : X) {g₁ : Λ → ℂ}
    (hg₁ : IsUpperSolution (H x₀) (walkMatrix c Λ) (u x₀) z g₁) :
    ∃ g : X → Λ → ℂ, Continuous g ∧ (∀ x, IsUpperSolution (H x) (walkMatrix c Λ) (u x) z (g x)) ∧ g x₀ = g₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty Λ := by
      obtain ⟨a, rfl⟩ := hcube
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      simp only [cube, box, Finset.mem_Icc, Pi.le_def] at hx
      have h1 := hx.1 0
      have h2 := hx.2 0
      push_cast at h2
      omega
    have hsub : Subsingleton (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      ⟨fun A B => Matrix.ext fun i _ => isEmptyElim i.1⟩
    exact ⟨fun _ => g₁, continuous_const,
      fun x => ⟨hz, ⟨isUnit_of_subsingleton _, fun a => isEmptyElim a⟩, fun a => isEmptyElim a⟩, rfl⟩
  · obtain ⟨g, hgc, hg, huniq⟩ := QD.Lib.ClauseSetOpen.exists_continuous_upper hstab hc0 hc1
      (QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube hn) hc hdeg hM hz hH hu hHerm hu0 hu1
    exact ⟨g, hgc, hg, (huniq x₀ g₁ hg₁).symm⟩

/-- **The clauses at one parameter are open to the right** along a right-continuous Hermitian path. -/
lemma body_eventually_right (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) {ℓin : ℝ} (hL : 0 < ℓin) (μ : ℝ) (qpol qstar qm : ℕ) {z : ℂ}
    (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Λ → ℂ) {P : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hP : ∀ u, (P u).IsHermitian) (hcont : Tendsto P (𝓝[>] t) (𝓝 (P t)))
    (h : ∃ g, IsUpperSolution (P t) (walkMatrix c Λ) t z g ∧
      QD.Lib.ClauseSetOpen.Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qm z t g
        (shiftedResolvent (P t) (walkMatrix c Λ) t z g) G₀ g₀) :
    ∀ᶠ u in 𝓝[>] t, ∃ g, IsUpperSolution (P u) (walkMatrix c Λ) u z g ∧
      QD.Lib.ClauseSetOpen.Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qm z u g
        (shiftedResolvent (P u) (walkMatrix c Λ) u z g) G₀ g₀ := by
  obtain ⟨g₁, hg₁, hb₁⟩ := h
  set S := walkMatrix c Λ with hS
  let X := HermStates Λ M
  have hH : Continuous fun x : X => (Matrix.of x.1.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    continuous_fst.comp continuous_subtype_val
  have hu : Continuous fun x : X => x.1.2 := continuous_snd.comp continuous_subtype_val
  let x₀ : X := ⟨(Matrix.of.symm (P t), t), hP t, ht0, ht1⟩
  obtain ⟨g, hgc, hg, hgx₀⟩ := exists_upper_branch hstab hc0 hc1 hcube hc hdeg hM hg₁.1 hH hu
    (fun x => x.2.1) (fun x => x.2.2.1) (fun x => x.2.2.2.le) x₀ hg₁
  have hGc : Continuous fun x : X => shiftedResolvent (Matrix.of x.1.1) S x.1.2 z (g x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h := QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (S := S) (z := z)
      (q := (Matrix.of x.1.1, x.1.2, g x)) (hg x).2.1.1
    exact h.comp (f := fun x : X => ((Matrix.of x.1.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), x.1.2, g x))
      (hH.prodMk (hu.prodMk hgc)).continuousAt
  have hU := QD.Lib.ClauseSetOpen.isOpen_body (fun x j => hc0.le.trans (hc x j)) hdeg 𝒬 hL μ qpol qstar qm hg₁.1 hu
    (fun x => x.2.2.1) (fun x => x.2.2.2) hgc hGc (continuous_const (y := G₀)) (continuous_const (y := g₀))
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have hx₀ : (x₀ : (Λ × Fin M → Λ × Fin M → ℂ) × ℝ) ∈ V := by
    have hmem : x₀ ∈ Subtype.val ⁻¹' V := by
      rw [hVU]
      change QD.Lib.ClauseSetOpen.Body S 𝒬 ℓin μ qpol qstar qm z t (g x₀)
        (shiftedResolvent (P t) S t z (g x₀)) G₀ g₀
      rw [hgx₀]
      exact hb₁
    exact hmem
  have hlim : Tendsto (fun u => ((Matrix.of.symm (P u) : Λ × Fin M → Λ × Fin M → ℂ), u)) (𝓝[>] t)
      (𝓝 (x₀ : (Λ × Fin M → Λ × Fin M → ℂ) × ℝ)) :=
    hcont.prodMk_nhds nhdsWithin_le_nhds
  have h1 : ∀ᶠ u in 𝓝[>] t, u < 1 := (gt_mem_nhds ht1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlim (hV.mem_nhds hx₀), h1, self_mem_nhdsWithin] with u hu hu1 htu
  let x : X := ⟨(Matrix.of.symm (P u), u), hP u, ht0.trans (le_of_lt htu), hu1⟩
  have hmem : x ∈ Subtype.val ⁻¹' V := hu
  rw [hVU] at hmem
  exact ⟨g x, hg x, hmem⟩

end QD.M8PersistClaim
