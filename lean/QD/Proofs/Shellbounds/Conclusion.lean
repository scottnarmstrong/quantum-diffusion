module

public import QD.Proofs.Shellbounds.GoodSet

/-!
# Proposition 19.4: the shell bounds on the good set

On a matrix of the good set, for every calculus `Φ`, the map
`Y(λ) = [Im G]_{𝖢⁺𝖢⁺}(λ+i0)` satisfies (i)–(iii) of Definition 19.2 with the constant `K`, provided the numerical inequalities
of
the last paragraph of the proof hold:
* (i) `‖H_{𝖢⁺𝖢⁺}‖ ≤ |𝖢⁺| M bn ≤ K`; the hopping blocks from the hypothesis; `‖A(λ)⁻¹‖ ≤ (r⁻¹ - δ)⁻¹ ≤ K` from the mesh by the
  resolvent identity `A(λ) = A(E') - (λ - E')`;
* (ii) Stieltjes inversion (`inner_indicator_eq`), `Y(λ) ⪰ 0` as a limit of positive matrices, `‖Y(λ)‖ ≤ r + 1 + ε ≤ K`;
* (iii) `‖Y(λ) - X(E')‖ ≤ ε` ((15.2) through the height `η ≤ η_L`, and the resolvent identity in the energy), so
  `ℛ^* Y(λ) ℛ ⪰ θ - r² ε ≥ K⁻¹`.
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.GoodHamSet QD.Lib.ResolventLimit UnboundedSpectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Shellbounds

variable {M : ℕ}

/-- **The shell bounds on the good set** (proof of Proposition 19.4), for every calculus. -/
theorem shellBounds_of_mem (hSA : SelfAdjointResolvent.Stmt) (hStone : StoneFormula.Stmt) {x₀ : Site} {l : ℕ}
    {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)} (ht : IsCauchyGrid a b t) {s : Set (ℝ × ℝ)}
    {ηL e₁ bn c r η θ δ ε K : ℝ} {mesh : Finset ℝ} (hηL : 0 < ηL) (hs : IsHeightGrid a b ηL s) (hη : 0 < η)
    (hηηL : η ≤ ηL) (hmesh : ∀ x ∈ Set.Icc a b, ∃ E ∈ mesh, |x - E| ≤ δ) (hbn : 0 ≤ bn) (he₁ : 0 ≤ e₁) (hδ : 0 ≤ δ)
    (hε : (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) * (2 * e₁ + δ * (η⁻¹ * η⁻¹)) ≤ ε)
    (hK1 : (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) * bn ≤ K) (hK2 : K⁻¹ ≤ c) (hr : 0 < r⁻¹ - δ)
    (hK3 : (r⁻¹ - δ)⁻¹ ≤ K) (hK4 : r + 1 + ε ≤ K) (hK5 : K⁻¹ ≤ θ - r ^ 2 * ε)
    {h : Mat M} (hh : h ∈ goodSet x₀ l t s ηL e₁ bn c r η θ mesh)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) :
    ∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
      ShellBoundsWith h Φ x₀ l K (Set.Icc a b) Y ∧
        ∀ E ∈ Set.Icc a b, IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) (Y E) := by
  obtain ⟨⟨⟨⟨⟨g, hc⟩, hht⟩, hent⟩, hhop⟩, hmc⟩ := hh
  set P := shellBall x₀ (l + 1) with hP
  have hr0 : 0 < r := by
    have h1 : 0 < r⁻¹ := lt_of_le_of_lt hδ (by linarith only [hr])
    exact inv_pos.1 h1
  have hunif : ∀ x y : P × Fin M, TendstoUniformlyOn (fun q E => entMat P h (E, q) x y)
      (fun E => bvMat P h E x y) (𝓝[>] 0) (Set.Icc a b) := fun x y =>
    (tendstoUniformlyOn_bv hSA ht g hc (mem_orb x) (mem_orb y)).1
  have hcont : ∀ x y : P × Fin M, ContinuousOn (fun E => bvMat P h E x y) (Set.Icc a b) := fun x y =>
    (tendstoUniformlyOn_bv hSA ht g hc (mem_orb x) (mem_orb y)).2
  have hlim : ∀ E ∈ Set.Icc a b, ∀ x y : P × Fin M,
      Tendsto (fun q => entMat P h (E, q) x y) (𝓝[>] 0) (𝓝 (bvMat P h E x y)) := fun E hE x y =>
    (hunif x y).tendsto_at hE
  -- the boundary values are near the height `η`
  have hnear : ∀ E ∈ Set.Icc a b, ∀ x y : P × Fin M, ‖bvMat P h E x y - entMat P h (E, η) x y‖ ≤ 2 * e₁ := by
    intro E hE x y
    have h1 : ∀ q ∈ Set.Ioc 0 ηL, ‖entMat P h (E, q) x y - entMat P h (E, ηL) x y‖ ≤ e₁ := fun q hq =>
      le_of_mem_heightSet hSA hηL hs g hht (mem_orb x) (mem_orb y) hE hq
    have h2 : ‖bvMat P h E x y - entMat P h (E, ηL) x y‖ ≤ e₁ := norm_bv_sub_le hηL (hlim E hE x y) h1
    have h3 := h1 η ⟨hη, hηηL⟩
    have h4 := norm_sub_le_norm_sub_add_norm_sub (bvMat P h E x y) (entMat P h (E, ηL) x y) (entMat P h (E, η) x y)
    rw [norm_sub_rev (entMat P h (E, ηL) x y)] at h4
    linarith only [h2, h3, h4]
  set Y : ℝ → Matrix (P × Fin M) (P × Fin M) ℂ := fun E => matImPart (bvMat P h E) with hY
  have hYX : ∀ E ∈ Set.Icc a b, ∀ E' : ℝ, |E - E'| ≤ δ →
      matOpNorm (Y E - matImPart (entMat P h (E', η))) ≤ ε := by
    intro E hE E' hd
    rw [hY, ← QD.Lib.M9TransportShared.matImPart_sub_eq]
    refine (matOpNorm_le_card_mul (by positivity) (norm_matImPart_apply_le (fun x y => ?_))).trans hε
    have h1 := hnear E hE x y
    have h2 := norm_ent_sub_le hSA g (x.1.1, x.2) (y.1.1, y.2) (s := E) (E := E') hη
    have h3 : |E - E'| * (η⁻¹ * η⁻¹) ≤ δ * (η⁻¹ * η⁻¹) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (bvMat P h E x y) (entMat P h (E, η) x y) (entMat P h (E', η) x y)
    rw [Matrix.sub_apply]
    change ‖bvMat P h E x y - entMat P h (E', η) x y‖ ≤ _
    change ‖entMat P h (E, η) x y - entMat P h (E', η) x y‖ ≤ _ at h2
    linarith only [h1, h2, h3, h4]
  have hYc : ContinuousOn Y (Set.Icc a b) :=
    continuous_matImPart.comp_continuousOn (continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => hcont x y)
  refine ⟨Y, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact (matOpNorm_le_card_mul hbn fun x y => hent x y).trans hK1
  · exact fun k hk u => (mul_le_mul_of_nonneg_right hK2 (QD.Lib.L1Shells.vecNorm2_nonneg u)).trans (hhop k hk u)
  · intro E hE
    obtain ⟨E', hE', hd⟩ := hmesh E hE
    obtain ⟨m1, -, -, -⟩ := hmc E' hE'
    have hlow : ∀ u, r⁻¹ * vecNorm2 u ≤ vecNorm2 (ballMatrix h x₀ l (E' : ℂ) *ᵥ u) := fun u => by
      rw [inv_mul_le_iff₀ hr0]
      exact m1 u
    have hA : ballMatrix h x₀ l (E : ℂ) = ballMatrix h x₀ l (E' : ℂ) - ((E : ℂ) - E') • (1 : Matrix _ _ ℂ) := by
      simp only [ballMatrix, sub_smul]
      abel
    have hw : ‖(E : ℂ) - E'‖ ≤ δ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hd
    have hl : ∀ u, (r⁻¹ - δ) * vecNorm2 u ≤ vecNorm2 (ballMatrix h x₀ l (E : ℂ) *ᵥ u) := fun u => by
      rw [hA]
      refine le_trans ?_ (lower_sub_smul hlow ((E : ℂ) - E') u)
      exact mul_le_mul_of_nonneg_right (by linarith only [hw]) (QD.Lib.L1Shells.vecNorm2_nonneg u)
    obtain ⟨hU, hinv⟩ := isUnit_of_lower hr hl
    exact ⟨hU, hinv.trans hK3⟩
  · rw [← Set.piecewise_eq_indicator]
    exact hYc.measurable_piecewise continuousOn_const measurableSet_Icc
  · intro E hE
    refine ⟨?_, ?_⟩
    · have htend : Tendsto (fun q => matImPart (entMat P h (E, q))) (𝓝[>] 0) (𝓝 (Y E)) :=
        (continuous_matImPart.tendsto _).comp (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => hlim E hE x y)
      exact QD.Lib.BranchRegularity.isClosed_posSemidef.mem_of_tendsto htend
        (eventually_nhdsWithin_of_forall fun q hq => posSemidef_entMat hSA g hq)
    · obtain ⟨E', hE', hd⟩ := hmesh E hE
      obtain ⟨-, -, m3, -⟩ := hmc E' hE'
      have h1 := hYX E hE E' hd
      have h2 := norm_add_le (Y E - matImPart (entMat P h (E', η))) (matImPart (entMat P h (E', η)))
      rw [sub_add_cancel] at h2
      change ‖Y E‖ ≤ K
      change ‖Y E - matImPart (entMat P h (E', η))‖ ≤ ε at h1
      change ‖matImPart (entMat P h (E', η))‖ ≤ r + 1 at m3
      linarith only [h1, h2, m3, hK4]
  · exact fun v v' B hB hBsub => inner_indicator_eq hSA hStone g hΦ hunif v v' hB hBsub
  · intro E hE
    obtain ⟨E', hE', hd⟩ := hmesh E hE
    obtain ⟨-, m2, -, m4⟩ := hmc E' hE'
    have hD : (Y E - matImPart (entMat P h (E', η))).IsHermitian := by
      rw [hY, ← QD.Lib.M9TransportShared.matImPart_sub_eq]
      exact QD.Lib.ImaginaryTools.isHermitian_matImPart _
    exact QD.Lib.PosSemidefShift.posSemidef_sub_smul_of_le (posSemidef_perturb m4 hD (hYX E hE E' hd) m2) hK5
  · intro E hE
    refine ⟨fun x y => Matrix.of fun o o' => bv (x.1, o) (y.1, o') h E,
      fun x y => isBoundaryBlock_of_tendsto g hΦ fun o o' => hlim E hE (x, o) (y, o'), ?_⟩
    ext p q
    simp only [hY, matImPart, imBoundaryMatrix, bvMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, smul_eq_mul]

end QD.Shellbounds
