module

public import QD.Statements.M6.M6PoleLevelClaim
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proposition 10.3: the pole-level bound passes to limits (§10.2)

"Given `C_op > 16`, let `λ_{xy} > ‖𝒦_{xy}‖` solve (10.9) … The solution is smooth in the matrix entries." The bound
`λ_{xy} ≤ C_op` of (10.10) is closed along a converging sequence of resolvents and lengths: the level of
`𝒦_{xy} = p⁻¹ 𝒟(G_{xy}) = 𝒟(p⁻¹ G_{xy})` is `F(p⁻¹ G_{xy})` for the smooth level function `F` of `M6PoleLevelClaim`, and it
is
the only level (`∃!` of `M6PoleLevelClaim`). Also: the bound gives the block bound `‖G_{xy}‖ ≤ C_op p(x, y)`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `r 𝒟(B) = 𝒟(r B)` for a real `r`. -/
lemma smul_dilation (r : ℝ) (B : Matrix (Fin M) (Fin M) ℂ) :
    ((r : ℝ) : ℂ) • dilation B = dilation (((r : ℝ) : ℂ) • B) := by
  unfold dilation
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.conjTranspose_apply]

/-- The profile is positive. -/
lemma profile_pos' {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    0 < profile Cpr q h x y := by
  unfold profile
  have h1 : (0 : ℝ) < 1 + (supDist x y : ℝ) := by positivity
  have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * h) := by positivity
  positivity

/-- The profile is continuous in the length where the length is positive. -/
lemma continuousAt_profile {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    ContinuousAt (fun J => profile Cpr q J x y) h := by
  unfold profile
  have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * h) := by positivity
  refine continuousAt_const.mul ?_
  refine ContinuousAt.rpow_const ?_ (Or.inl h2.ne')
  refine continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul continuousAt_id) ?_)
  positivity

/-- **The pole-level bound passes to limits.** -/
theorem poleLevel_le_of_tendsto (hPL : QD.M6PoleLevelClaim.Stmt) (hM : 1 ≤ M) {Cop Cpr q : ℝ} (hCop : 16 < Cop)
    (hC : 0 < Cpr) (hq : 0 < q) {α : Type*} {l : Filter α} [l.NeBot]
    {Gk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {hk : α → ℝ} {h : ℝ}
    (hG : Tendsto Gk l (𝓝 G)) (hh : Tendsto hk l (𝓝 h)) (hpos : 0 < h) (x y : Λ)
    (hbd : ∀ᶠ k in l, ∀ lam : ℝ, M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (hk k) (Gk k) x y) lam → lam ≤ Cop) :
    ∀ lam : ℝ, M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) lam → lam ≤ Cop := by
  obtain ⟨huniq, ⟨F, hF, hFc⟩, -⟩ := hPL M hM Cop hCop
  set B : α → Matrix (Fin M) (Fin M) ℂ :=
    fun k => (((profile Cpr q (hk k) x.1 y.1)⁻¹ : ℝ) : ℂ) • block (Gk k) x y with hBdef
  set B₀ : Matrix (Fin M) (Fin M) ℂ := (((profile Cpr q h x.1 y.1)⁻¹ : ℝ) : ℂ) • block G x y with hB₀
  have hsc : ∀ (J : ℝ) (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M6.scaledDilation Cpr q J G' x y = dilation ((((profile Cpr q J x.1 y.1)⁻¹ : ℝ) : ℂ) • block G' x y) :=
    fun J G' => smul_dilation _ _
  -- the levels along the sequence are at most `C_op`
  have hFk : ∀ᶠ k in l, F (B k) ≤ Cop := by
    filter_upwards [hbd] with k hk'
    refine hk' _ ?_
    rw [hsc]
    exact hF _
  -- the scaled blocks converge
  have hp : Tendsto (fun k => profile Cpr q (hk k) x.1 y.1) l (𝓝 (profile Cpr q h x.1 y.1)) :=
    (continuousAt_profile hC hq hpos x.1 y.1).tendsto.comp hh
  have hpinv : Tendsto (fun k => (((profile Cpr q (hk k) x.1 y.1)⁻¹ : ℝ) : ℂ)) l
      (𝓝 (((profile Cpr q h x.1 y.1)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hp.inv₀ (profile_pos' hC hq hpos x.1 y.1).ne')
  have hblock : Tendsto (fun k => block (Gk k) x y) l (𝓝 (block G x y)) := by
    have hc : Continuous fun G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => block G' x y := by
      unfold block
      fun_prop
    exact (hc.tendsto G).comp hG
  have hB : Tendsto B l (𝓝 B₀) := hpinv.smul hblock
  have hlim : F B₀ ≤ Cop := le_of_tendsto ((hFc.continuous.tendsto B₀).comp hB) hFk
  -- the level at the limit is `F B₀`
  intro lam hlam
  have hr : 0 < (profile Cpr q h x.1 y.1)⁻¹ := inv_pos.2 (profile_pos' hC hq hpos x.1 y.1)
  have hF₀ : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) (F B₀) := by
    rw [hsc]
    exact hF _
  obtain ⟨lam₀, -, hu⟩ := (huniq _ (block G x y) hr).1
  have e : lam = F B₀ := (hu lam hlam).trans (hu (F B₀) hF₀).symm
  rw [e]
  exact hlim

/-- **The block bound from the level** (§10.2): `λ_{xy} ≤ C_op` gives `‖G_{xy}‖ ≤ C_op p(x, y)`. -/
theorem block_le_of_poleLevel (hPL : QD.M6PoleLevelClaim.Stmt) (hM : 1 ≤ M) {Cop Cpr q h : ℝ} (hCop : 16 < Cop)
    (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ)
    (hbd : ∀ lam : ℝ, M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) lam → lam ≤ Cop) :
    matOpNorm (block G x y) ≤ Cop * profile Cpr q h x.1 y.1 := by
  obtain ⟨huniq, -, hblk⟩ := hPL M hM Cop hCop
  have hr : 0 < (profile Cpr q h x.1 y.1)⁻¹ := inv_pos.2 (profile_pos' hC hq hh x.1 y.1)
  obtain ⟨⟨lam, hlam, -⟩, -⟩ := huniq _ (block G x y) hr
  exact hblk Λ Cpr q h hC hq hh G x y lam hlam (hbd lam hlam)

end QD.Initial
