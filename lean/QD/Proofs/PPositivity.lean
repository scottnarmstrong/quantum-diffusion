module

public import QD.Statements.M10.PPositivity
public import QD.Statements.M10.M10Density
public import QD.Statements.M10.M10Strip
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M10.BoundaryAsClaim
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import QD.Proofs.PPositivity.Moments

/-!
# Proof of Proposition 15.3 (positivity and moments)  

The two inputs that carry structural parameters (Lemma 15.5, `BoundaryAsClaim`) are applied on `I` itself and their thresholds are
combined. Step 1 is `QD.PPositivity.positive_of`, on the almost sure event of `BoundaryAsClaim`; Steps 2 and 3 are
`QD.PPositivity.moments_part`. The inputs Lemma 15.6 and Proposition 15.2 are not used: no clause of the statement is about the
spectral measures, and the facts of Proposition 15.2 that the proof reads are those of `BoundaryAsClaim`.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace QD.PPositivity

/-- **Proposition 15.3**. -/
theorem proof : QD.M10Density.Stmt → QD.M10Strip.Stmt → QD.PBoundary.Stmt → QD.PCut.Stmt → QD.BoundaryAsClaim.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → QD.PPositivity.Stmt := by
  intro _ hStrip _ hPC hBA hSA cstar hc0 hc12 a a' b' b ha haa' hab' hbb hb
  have ha' : -2 < a' := ha.trans haa'
  have hb' : b' < 2 := hbb.trans hb
  obtain ⟨ν1, γ1, hν1, hγ1, Cemp1, qS1, m1, hS⟩ := hStrip cstar hc0 hc12 a' b' ha' hab' hb'
  obtain ⟨ν2, γ2, hν2, hγ2, Cemp2, qS2, m2, hA⟩ := hBA cstar hc0 hc12 a' b' ha' hab' hb'
  refine ⟨min ν1 ν2, min γ1 γ2, lt_min hν1 hν2, lt_min hγ1 hγ2, fun u v w => max (Cemp1 u v w) (Cemp2 u v w),
    fun t => max (qS1 t) (qS2 t), fun t => max (m1 t) (m2 t), fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨Cs, C₀, c₀, C', hc₀, hS⟩ := hS p hp h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _))
    Cemp ((le_max_left _ _).trans h7) ((le_max_left _ _).trans h8) h9 ((le_max_left _ _).trans h10)
  obtain ⟨Cb, MB, hA⟩ := hA p hp h1 h2 h3 h4 (h5.trans (min_le_right _ _)) (h6.trans (min_le_right _ _))
    Cemp ((le_max_right _ _).trans h7) ((le_max_right _ _).trans h8) h9 ((le_max_right _ _).trans h10)
  intro B
  have hp' := hp
  obtain ⟨hν0, hν16, -, hb₃, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp'
  have hνq : p.ν₀ < 1 / 4 := lt_of_le_of_lt hν16 (by norm_num)
  have hB : 200 ≤ B := by
    have h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    change (200 : ℝ) ≤ p.B
    linarith only [h, hb₃]
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  refine ⟨?_, moments_part hPC hSA hc0 hc12 ha' hb' hB hν0 hνq hc₀ hS ⟨MB, hA⟩⟩
  obtain ⟨C, hC⟩ : ∃ t : ℝ, t = max Cb 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ le_max_right _ _
  have hCb : Cb ≤ C := hC ▸ le_max_left _ _
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_positiveSize hνq C)).and (eventually_ge_atTop MB))
  refine ⟨M₀, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW => ?_⟩
  obtain ⟨hsize, hMB⟩ := hM₀ M hM
  filter_upwards [hA M hMB cf hcf hdeg Ω mΩ P ℱ W hW] with ω hω Φ hΦ
  obtain ⟨hU, hlev⟩ := hω Φ hΦ
  refine positive_of hB hνq hC0 hsize (fun x y E hE => ?_) fun x => ?_
  · obtain ⟨Bf, -, h⟩ := hU x y
    exact ⟨Bf E, h.tendsto_at hE⟩
  filter_upwards [hlev x] with j hj
  have h0 : 0 ≤ lengthJ M B j :=
    zero_le_one.trans ((QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1).2 j)
  have hle : Cb * lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ C * lengthJ M B j ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right hCb (Real.rpow_nonneg h0 _)
  refine ⟨fun E hE η hη1 hη2 x' hx' y => ?_, fun E hE x' hx' y => ?_⟩
  · obtain ⟨h1, h2, hrest⟩ := hj.1 E hE η hη1 hη2 x' hx' y
    exact ⟨h1.trans hle, h2.trans hle, hrest⟩
  · obtain ⟨h1, h2, h3⟩ := hj.2 E hE x' hx' y
    exact ⟨fun η hη hη' => ⟨(h1 η hη hη').1.trans hle, (h1 η hη hη').2.trans hle⟩,
      fun Bc hBc => (h2 Bc hBc).trans hle, fun Br hBr => (h3 Br hBr).trans hle⟩

end QD.PPositivity
