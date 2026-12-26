module

public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.M10Strip
public import QD.Statements.M10.PCut
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import QD.Proofs.PBoundary.Tools
public import QD.Lib.CutBlock
public import QD.Lib.ImPartPerturb
public import QD.Lib.ImaginaryTools
public import QD.Lib.CubeDist

/-!
# Proof of Proposition 15.2 (boundary values)  

The event is the intersection of the events of Lemma 15.5 at the lengths `J_k`, `k ≥ j`, about `x`, and of the event of
Proposition 15.1
on the cube of side `⌈J^{40}⌉` about `x`. On it the successive endpoints `η_{J_k}` give the bound between `η_J` and every smaller
height, hence the limit at zero; the diagonal bounds follow from those of the strip at `η_J`, and the distant blocks from (15.1)
on the small cube. The resolvent of a self-adjoint operator is not used: every clause is about a given calculus.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder ENNReal NNReal

namespace QD.PBoundary

variable {M : ℕ}

/-- **(15.2) for one block** (proof of Proposition 15.2): from the strip bounds at every level `k ≥ j` for a function of the
height. -/
lemma boundary_of_levels {B C₁ : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ C₁) (j : ℕ) (f : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (hq : lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hstep : ∀ k, j ≤ k → ∀ η : ℝ, etaOf (lengthJ M B k ^ B) ≤ η → η ≤ etaOf (lengthJ M B k) →
      ‖f η - f (etaOf (lengthJ M B k))‖ ≤ C₁ * lengthJ M B k ^ (-(1 / 4 : ℝ))) :
    ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) ∧
      ‖L - f (etaOf (lengthJ M B j))‖ ≤ 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ etaOf (lengthJ M B j) →
        ‖f η - f (etaOf (lengthJ M B j))‖ ≤ 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hmono, h1⟩ := lengthJ_mono (M := M) (one_le_two.trans hB)
  have h0 : ∀ k, 0 < lengthJ M B k := fun k => one_pos.trans_le (h1 k)
  have hqm : ∀ m, lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := fun m =>
    (Real.rpow_le_rpow_of_nonpos (h0 j) (hmono (Nat.le_add_right j m)) (by norm_num)).trans hq
  have h12 : ∀ m, lengthJ M B (j + m) ^ (-12 : ℝ) ≤ 1 / 2 := fun m =>
    (Real.rpow_le_rpow_of_exponent_le (h1 _) (by norm_num)).trans (hqm m)
  have ha : ∀ k, 0 < etaOf (lengthJ M B k) := fun k => Real.rpow_pos_of_pos (h0 k) _
  have haa : Antitone fun k => etaOf (lengthJ M B k) := fun k l hkl =>
    Real.rpow_le_rpow_of_nonpos (h0 k) (hmono hkl) (by norm_num)
  have hstart : ∀ m η, 0 < η → η ≤ etaOf (lengthJ M B (j + m)) →
      ‖f η - f (etaOf (lengthJ M B (j + m)))‖ ≤ C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ))) := by
    intro m η hη hη0
    have ht := tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 1 / 4) (j + m) (hqm m)
    have ht12 := tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 12) (j + m) (h12 m)
    have hlim : Tendsto (fun n => etaOf (lengthJ M B (j + m + n))) atTop (𝓝 0) := ht12.1.tendsto_atTop_zero
    refine (norm_sub_le_tsum f (fun n => etaOf (lengthJ M B (j + m + n)))
      (fun n => C₁ * lengthJ M B (j + m + n) ^ (-(1 / 4 : ℝ)))
      (fun k l hkl => haa (Nat.add_le_add_left hkl _)) hlim (ht.1.mul_left C₁)
      (fun n => mul_nonneg hC (Real.rpow_nonneg (h0 _).le _))
      (fun n t ht1 ht2 => hstep (j + m + n) ((Nat.le_add_right j m).trans (Nat.le_add_right _ n)) t ht1 ht2)
      hη hη0).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ht.2 hC
  have hb : Tendsto (fun m => C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have ht := (tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 1 / 4) j hq).1.tendsto_atTop_zero
    simpa only [mul_zero] using (ht.const_mul 2).const_mul C₁
  obtain ⟨L, hL, hLb⟩ := exists_limit f (fun m => etaOf (lengthJ M B (j + m)))
    (fun m => C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)))) (fun m => ha _) hb hstart
  have e : C₁ * (2 * lengthJ M B j ^ (-(1 / 4 : ℝ))) = 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) := by ring
  exact ⟨L, hL, hLb.trans_eq e, fun η hη hη0 => (hstart 0 η hη hη0).trans_eq e⟩

/-- **(15.2)** (proof of Proposition 15.2), column and row, from the events of the levels `k ≥ j`.
-/
lemma boundary_blocks {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {I' : Set ℝ} {B ν₀ Cs C₁ C : ℝ} {j : ℕ} {x : Site}
    (hB : 2 ≤ B) (hCs : Cs ≤ C₁) (hC₁ : 0 ≤ C₁) (hC : 2 * C₁ ≤ C)
    (hstrip : ∀ k, j ≤ k → StripBounds Φ I' B ν₀ Cs (lengthJ M B k) x)
    (hq : lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2) {E : ℝ} (hE : E ∈ I') (y : Site) :
    let G : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
      fun η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
    let J := lengthJ M B j
    (∃ Bc, IsBoundaryBlock Φ E y x Bc) ∧ (∃ Br, IsBoundaryBlock Φ E x y Br) ∧
      (∀ η : ℝ, 0 < η → η ≤ etaOf J →
        matOpNorm (G η y x - G (etaOf J) y x) ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
        matOpNorm (G η x y - G (etaOf J) x y) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
      (∀ Bc, IsBoundaryBlock Φ E y x Bc → matOpNorm (Bc - G (etaOf J) y x) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
      (∀ Br, IsBoundaryBlock Φ E x y Br → matOpNorm (Br - G (etaOf J) x y) ≤ C * J ^ (-(1 / 4 : ℝ))) := by
  intro G J
  have h1 := (lengthJ_mono (M := M) (one_le_two.trans hB)).2
  have h0 : ∀ k, 0 ≤ lengthJ M B k := fun k => zero_le_one.trans (h1 k)
  have hx : ∀ k, x ∈ boxAround x (lengthJ M B k ^ (120 : ℝ)) := by
    intro k
    have h : supDist x x = 0 := by simp [supDist]
    change (supDist x x : ℝ) ≤ _
    rw [h, Nat.cast_zero]
    exact Real.rpow_nonneg (h0 k) _
  have hCq : ∀ k, Cs * lengthJ M B k ^ (-(1 / 4 : ℝ)) ≤ C₁ * lengthJ M B k ^ (-(1 / 4 : ℝ)) := fun k =>
    mul_le_mul_of_nonneg_right hCs (Real.rpow_nonneg (h0 k) _)
  have hle : 2 * C₁ * J ^ (-(1 / 4 : ℝ)) ≤ C * J ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (h0 j) _)
  obtain ⟨Lc, hLc, hLcb, hc⟩ := boundary_of_levels hB hC₁ j (fun η => G η y x) hq fun k hk η hη1 hη2 =>
    (hstrip k hk E hE η hη1 hη2 x (hx k) y).1.trans (hCq k)
  obtain ⟨Lr, hLr, hLrb, hr⟩ := boundary_of_levels hB hC₁ j (fun η => G η x y) hq fun k hk η hη1 hη2 =>
    (hstrip k hk E hE η hη1 hη2 x (hx k) y).2.1.trans (hCq k)
  refine ⟨⟨Lc, hLc⟩, ⟨Lr, hLr⟩, fun η hη hη0 => ⟨(hc η hη hη0).trans hle, (hr η hη hη0).trans hle⟩,
    fun Bc hBc => ?_, fun Br hBr => ?_⟩
  · rw [tendsto_nhds_unique hBc hLc]
    exact hLcb.trans hle
  · rw [tendsto_nhds_unique hBr hLr]
    exact hLrb.trans hle

/-- **The distant blocks at `η_J`** (proof of Proposition 15.2): (15.1) on the cube about `x`, for the column and, through the
adjoint, the
row; the finite output vanishes outside the cube. -/
lemma far_blocks {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∉ Λ) (A : Hil M →L[ℂ] Hil M)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {β R : ℝ} (hβ : 0 ≤ β) (hR : ∀ y : Site, y ∉ Λ → R ≤ supDist x y)
    (h : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
      ‖A ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖ ∧
      ‖ContinuousLinearMap.adjoint A ψ - extendCubeVec (G₂ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖) :
    ‖siteBlock M A y x‖ ≤ β ∧ ‖siteBlock M A x y‖ ≤ β := by
  have hsupp : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x) →
      ∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ) := by
    intro ψ hψ p hp
    rw [hψ p hp]
    exact ⟨hx, hR⟩
  have h1 := QD.Lib.CutBlock.cut_block A G₁ hx hβ (fun ψ hψ => (h ψ (hsupp ψ hψ)).1) y
  have h2 := QD.Lib.CutBlock.cut_block (ContinuousLinearMap.adjoint A) G₂ hx hβ (fun ψ hψ => (h ψ (hsupp ψ hψ)).2) y
  rw [dite_eq_right hy, sub_zero] at h1 h2
  rw [QD.Lib.CutBlock.siteBlock_adjoint, Matrix.l2_opNorm_conjTranspose] at h2
  exact ⟨h1, h2⟩

/-- **The diagonal bound of (15.3)** (proof of Proposition 15.2): the bounds at `η_J` persist at the boundary, as
`C q ≤ ¼ J^{-ν₀}`. -/
lemma diagonal_bounds {G B' : Matrix (Fin M) (Fin M) ℂ} {J ν₀ e : ℝ} (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (he : 0 < e)
    (hsmall : e ≤ (1 / 4) * J ^ (-ν₀)) (hG : ‖G‖ ≤ 2 * J ^ ν₀)
    (him : Matrix.PosSemidef (matImPart G - (((1 / 2 : ℝ) * J ^ (-ν₀) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))
    (hB : ‖B' - G‖ ≤ e) :
    Matrix.PosSemidef (matImPart B' - (((1 / 4 : ℝ) * J ^ (-ν₀) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
      Matrix.PosSemidef ((((3 : ℝ) * J ^ ν₀ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart B') := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hpos : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  refine ⟨QD.Lib.ImPartPerturb.posSemidef_imPart_perturb he him hB (by linarith only [hsmall]), ?_⟩
  refine (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart B')
    (mul_pos three_pos hpos) ?_).1
  have hneg : J ^ (-ν₀) ≤ J ^ ν₀ := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν])
  have hn := norm_le_norm_add_norm_sub' B' G
  exact (QD.Lib.MatImPart.norm_matImPart_le B').trans (by linarith only [hn, hG, hB, hsmall, hneg, hpos])

/-- **Proposition 15.2**. -/
theorem proof : QD.M10Strip.Stmt → QD.PCut.Stmt → UnboundedSpectral.SelfAdjointResolvent.Stmt → QD.PBoundary.Stmt := by
  intro hStrip hPC _ cstar hc0 hc12 a a' b' b ha haa' hab' hbb hb
  obtain ⟨Cc, cc, hCc, hcc, CD, hPC⟩ := hPC
  have hab : a ≤ b := by linarith only [haa', hab', hbb]
  obtain ⟨νm, γm, hνm, hγm, Cemp₀, qStar₀, m₀, hS⟩ := hStrip cstar hc0 hc12 a b ha hab hb
  refine ⟨νm, γm, hνm, hγm, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨Cs, C₀, c₀, C', -, hS⟩ := hS p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  intro ν₀ B
  have hp' := hp
  obtain ⟨hν0, hν16, -, hb₃, -, -, -, -, -, -, -, -, hB, -, -⟩ := hp'
  have hνq : p.ν₀ < 1 / 4 := lt_of_le_of_lt hν16 (by norm_num)
  have hB2 : 2 ≤ B := by
    have h := (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB)
    change (2 : ℝ) ≤ p.B
    linarith only [h, hb₃]
  have hB1 : 1 ≤ B := one_le_two.trans hB2
  obtain ⟨C₁, hC₁⟩ : ∃ t : ℝ, t = max Cs 0 := ⟨_, rfl⟩
  have hCs : Cs ≤ C₁ := hC₁ ▸ le_max_left _ _
  have hC0 : 0 ≤ C₁ := hC₁ ▸ le_max_right _ _
  refine ⟨2 * C₁ + 1, Cc, cc, hCc, hcc, fun D hD => ?_⟩
  obtain ⟨MS, hS⟩ := hS D hD
  have hev := (QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
    (eventually_length hD hνq hcc (2 * C₁ + 1) (CD D) Cc)).and (eventually_ge_atTop (max MS 1))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, 3, CD D, fun M hM cf hc hdeg Ω mΩ P ℱ W hW j x => ?_⟩
  intro J H blk n Λ bn H1 G
  obtain ⟨hlen, hM'⟩ := hM₀ M hM
  have hMS : MS ≤ M := (le_max_left _ _).trans hM'
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM'
  obtain ⟨hJ2, hJD, hJq, hJC, hJCb, hJlog, hJexp⟩ := hlen j
  change 2 ≤ J at hJ2
  change J ^ (-D) ≤ 1 / 2 at hJD
  change J ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 at hJq
  change 4 * (2 * C₁ + 1) ≤ J ^ (1 / 4 - p.ν₀) at hJC
  change 2 * |CD D| * (2 + Real.log 2) ≤ J at hJCb
  change 80 * |CD D| * Real.log J ≤ J at hJlog
  change 16 * Cc * (J ^ (186 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) ≤ 1 at hJexp
  have hJ1 : 1 ≤ J := one_le_two.trans hJ2
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  -- the cube
  have hX1 : 1 ≤ J ^ (40 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hn1 : J ^ (40 : ℝ) ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * J ^ (40 : ℝ) := by
    have h : (n : ℝ) < J ^ (40 : ℝ) + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
    linarith only [h, hX1]
  have hn : 1 ≤ n := by exact_mod_cast hX1.trans hn1
  obtain ⟨hxΛ, hfarΛ⟩ := centred_cube x hn
  have hbnJ : bn ≤ J := cutBound_le hM1 hJ1 hn hn2 hJCb hJlog
  have hT := (hPC cstar hc0 hc12 cf hc hdeg M hM1 Ω mΩ P ℱ W hW).2.2 D hD n Λ hn ⟨_, rfl⟩
  dsimp only at hT
  have hSk := fun i => hS M hMS cf hc hdeg Ω mΩ P ℱ W hW (j + i) x
  dsimp only at hSk
  -- the probability
  have htail := tail_levels (M := M) hB2 hD.le j hJD
  have hf0 : ∀ i, 0 ≤ lengthJ M B (j + i) ^ (-D) := fun i =>
    Real.rpow_nonneg (zero_le_one.trans ((lengthJ_mono hB1).2 _)) _
  have hsum : ∑' i, lengthJ M B (j + i) ^ (-D) + (n : ℝ) ^ (-D) ≤ 3 * J ^ (-D) := by
    have h1 : (n : ℝ) ^ (-D) ≤ J ^ (-D) := by
      refine Real.rpow_le_rpow_of_nonpos hJ0 (le_trans ?_ hn1) (neg_nonpos.2 hD.le)
      exact (Real.rpow_one J).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    have h2 : ∑' i, lengthJ M B (j + i) ^ (-D) ≤ 2 * J ^ (-D) := htail.2
    linarith only [h1, h2]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_add (tsum_nonneg hf0) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ENNReal.ofReal_tsum_of_nonneg hf0 htail.1]
  refine le_trans (measure_mono fun ω hω => ?_)
    ((measure_union_le _ _).trans (add_le_add ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hSk)) hT))
  by_contra hout
  rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hout
  have hcutω := not_not.1 hout.2
  have hstripω := fun i => not_not.1 (hout.1 i)
  -- the estimates on one path
  refine hω ⟨⟨hcutω.1, hcutω.2.1⟩, fun Φ hΦ => ⟨hcutω.2.2 Φ hΦ, ?_⟩⟩
  have hstrip : ∀ k, j ≤ k → StripBounds Φ (Set.Icc a b) B p.ν₀ Cs (lengthJ M B k) x := by
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (hstripω i Φ hΦ).1
  have hbd := fun (E : ℝ) (hE : E ∈ Set.Icc a b) (y : Site) =>
    boundary_blocks hB2 hCs hC0 (le_add_of_nonneg_right zero_le_one) hstrip hJq hE y
  refine ⟨hbd, fun E hE => ?_⟩
  have hE' : E ∈ Set.Icc a b := ⟨haa'.le.trans hE.1, hE.2.trans hbb.le⟩
  set q : ℝ := J ^ (-(1 / 4 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hJ0 _
  have hηJ : 0 < etaOf J := Real.rpow_pos_of_pos hJ0 _
  have hηJ1 : etaOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  refine ⟨fun y hy Bxy Byx hBxy hByx => ?_, fun Bxx hBxx => ?_⟩
  · have hyΛ : y ∉ Λ := by
      intro hyΛ
      have h : (supDist x y : ℝ) ≤ n := QD.Lib.CubeDist.supDist_le_of_cube (Λ := Λ) ⟨_, rfl⟩ ⟨x, hxΛ⟩ ⟨y, hyΛ⟩
      have h10 : (2 : ℝ) < J ^ (10 : ℝ) := by
        refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow zero_le_two hJ2 (by norm_num))
        norm_num
      have h50 : 2 * J ^ (40 : ℝ) < J ^ (50 : ℝ) := by
        rw [show (50 : ℝ) = 10 + 40 by norm_num, Real.rpow_add hJ0]
        exact mul_lt_mul_of_pos_right h10 (Real.rpow_pos_of_pos hJ0 _)
      linarith only [h, h50, hn2, hy]
    have hb0 : 0 ≤ bn := (norm_nonneg _).trans (hcutω.1 x x (Or.inl hxΛ))
    have hβ0 : 0 ≤ Cc * (n : ℝ) ^ 4 * bn * etaOf J ^ (-2 : ℤ) * Real.exp (-(cc * ((n : ℝ) / 3) * etaOf J / bn)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc.le (pow_nonneg (Nat.cast_nonneg _) _)) hb0)
        (zpow_nonneg hηJ.le _)) (Real.exp_pos _).le
    have hfar := far_blocks hxΛ hyΛ _ _ _ hβ0 hfarΛ fun ψ hψ =>
      hcutω.2.2 Φ hΦ E (etaOf J) ((n : ℝ) / 3) hηJ hηJ1 (div_nonneg (Nat.cast_nonneg _) zero_le_three) ψ hψ
    have hβq := far_small hCc hcc hJ1 hn1 hn2 hb0 hbnJ hJexp
    have h1 : ‖G Φ E (etaOf J) y x‖ ≤ q := hfar.1.trans hβq
    have h2 : ‖G Φ E (etaOf J) x y‖ ≤ q := hfar.2.trans hβq
    have hbd2 := boundary_blocks hB2 hCs hC0 le_rfl hstrip hJq hE' y
    have h3 : ‖Byx - G Φ E (etaOf J) y x‖ ≤ 2 * C₁ * q := hbd2.2.2.2.1 Byx hByx
    have h4 : ‖Bxy - G Φ E (etaOf J) x y‖ ≤ 2 * C₁ * q := hbd2.2.2.2.2 Bxy hBxy
    change ‖(2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)‖ ≤ (2 * C₁ + 1) * q
    have hI : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
    have h5 := norm_sub_le Bxy Byxᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h5
    have h6 := norm_le_norm_add_norm_sub' Bxy (G Φ E (etaOf J) x y)
    have h7 := norm_le_norm_add_norm_sub' Byx (G Φ E (etaOf J) y x)
    rw [norm_smul, hI]
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  · have h3 : ‖Bxx - G Φ E (etaOf J) x x‖ ≤ (2 * C₁ + 1) * q := (hbd E hE' x).2.2.2.1 Bxx hBxx
    have hηl : etaOf (J ^ B) ≤ etaOf J := by
      refine Real.rpow_le_rpow_of_nonpos hJ0 ?_ (by norm_num)
      exact (Real.rpow_one J).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ1 hB1)
    have hxx : x ∈ boxAround x (J ^ (120 : ℝ)) := by
      have h : supDist x x = 0 := by simp [supDist]
      change (supDist x x : ℝ) ≤ _
      rw [h, Nat.cast_zero]
      exact Real.rpow_nonneg hJ0.le _
    have hs := hstrip j le_rfl E hE' (etaOf J) hηl le_rfl x hxx x
    have hsmall : (2 * C₁ + 1) * q ≤ (1 / 4) * J ^ (-p.ν₀) := by
      have h := mul_le_mul_of_nonneg_right hJC hq0.le
      have e : J ^ (1 / 4 - p.ν₀) * q = J ^ (-p.ν₀) := by
        rw [hq, ← Real.rpow_add hJ0]
        ring_nf
      rw [e] at h
      linarith only [h]
    exact diagonal_bounds hJ1 hν0.le (mul_pos (by linarith only [hC0]) hq0) hsmall hs.2.2.1 hs.2.2.2.2.1 h3

end QD.PBoundary
