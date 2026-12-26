module

public import QD.Defs.M8.Setup
public import QD.Defs.M8.Weight
public import QD.Defs.M8.Count

/-!
# Examples for the definitions of §13 (`QD/Defs/M8`)

Each definition is exhibited on a small object.

* The setup at `M = 1`, `b₁ = b₂ = 2`, `c_box = 1`, `Θ = ℓ = 1`; the lengths, times, heights and parameters at `Θ = ℓ = ℓ_in = 1`
  and `M = 0` (`ℓ_in = 1`, `n_obs = 1`, `s₀ = s_fin = 0`, `R = 1`, `η_j = 2^j`, `z₀ = i`, `j_fin = 0`).
* (13.3) and (13.5) for `Y = 0` on the empty observation set (degenerate), the box diagonal bound for `Y = 0`.
* The orders of (13.10) at `Θ = ℓ = 1`, `n = 1`, `M = 0`, `ℓ_in = 2`, `C_vol = 2`, `q_pol = 4·10⁵`, `q_* = 10^{19}`,
  `q_in = 10^{33}`; `q_max`; the correction time `s₀`; the comparison path with `Ỹ' = 0`; the drift increment over `[a, a]`.
* The weights `Ψ`, `Ψ₋`, `Ψ_j` with no parameters (`ℓ_in^{12} Id`); the Fejér multiplier on the diagonal blocks.
* Oriented boxes, cells, the cube `Λ'` and its corner subcube contain the corner; `m_cells`, `m_rows` at `Θ = 1`; the range
  (13.4); adjacency of cells; `Ω`; the padding; the prescribed sites `{c}` at `k_* = 0`; the interpolation with no pivots
  (`p = 0`: `w = w'`, `G' = G`); `c_cut`, `u_x`, `c_many`, the balance condition and the quantile of a one-point set.

Weak examples (degenerate or by unfolding only): `QD.M8.InitialEstimate` and `QD.M8.InitialClauses` (a nondegenerate example needs
the value of the semicircle transform `QD.scStieltjes`, an integral, at `z_j`; exhibited on the empty cube), `QD.M8.BoxBounds`,
`QD.M8.StartEstimate` (empty sets), `QD.M8.fejerAverage` and `QD.M8.fejerDensity` (unfolding), `QD.M8.localResolvent` and
`QD.M8.IsGoodPair` (on the empty cube; a nondegenerate good pair needs `k` large).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8

/-- The one-site cube `{0}` and the empty cube. -/
abbrev Pt : Finset (Fin 3 → ℤ) := {0}
abbrev E0 : Finset (Fin 3 → ℤ) := ∅

/-! ### Setup, lengths, times, parameters -/

example : IsSetup 1 2 2 1 1 1 := by
  refine ⟨le_rfl, le_rfl, one_pos, ?_, ?_, ?_⟩ <;> simp

example : sideLength 1 = 1 := by simp [sideLength]
example : cellSide 1 = 1 := by simp [cellSide]
example : IsSmallOrbitalCase 0 1 := by simp [IsSmallOrbitalCase]
example : ellIn 0 1 = 1 := by simp [ellIn, IsSmallOrbitalCase]
example (cbox : ℝ) : nObs 0 1 cbox = 1 := by simp [nObs, IsSmallOrbitalCase, cellSide]
example : startTime 1 = 0 := by simp [startTime]
example : finTime 1 = 0 := by simp [finTime]
example : radius 1 = 1 := by simp [radius]
example (j : ℕ) : eta 1 j = 2 ^ j := by simp [eta]
example (E : ℝ) : param E 1 0 = Complex.I := by simp [param, eta, finTime]
example : jFin 1 1 = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  simp [eta]

/-! ### The initial estimate and the box estimate (degenerate: empty cube) -/

/-- Weak: on the empty cube, the first clause `‖H₀‖ ≤ R` of Definition 13.1 for `H₀ = 0`. -/
example : matOpNorm (0 : Matrix (E0 × Fin 1) (E0 × Fin 1) ℂ) ≤ radius 1 := by
  simp [matOpNorm, radius]

example (c C E ℓ ℓin : ℝ) (H : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) :
    BoxBounds c C E ℓ ℓin 0 ∅ H 0 := by
  refine ⟨by simp, Matrix.PosSemidef.zero, ?_, by simp, ?_, by simp⟩
  · have : orbProjSet (Λ := Pt) 1 (∅ : Finset (Fin 3 → ℤ)) = 0 := by
      ext p q; simp [orbProjSet, Matrix.diagonal]
    simp [this, Matrix.PosSemidef.zero]
  · simp

example (C : ℝ) (hC : 0 ≤ C) (Λobs : Finset (Fin 3 → ℤ)) : BoxDiagBound (Λ := Pt) (M := 1) C Λobs 0 := by
  intro x _
  have : block (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) x x = 0 := rfl
  simp [this, matOpNorm, hC]

/-! ### Orders, corrections -/

example : Orders 0 1 1 2 1 2 (4 * 10 ^ 5) (10 ^ 19) (10 ^ 33) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

example : qMax 5 2 = 11 := rfl

example (ℓ ℓin : ℝ) : IsCorrectionTime ℓ ℓin (startTime ℓin) := Or.inl rfl

example (Hhat : ℝ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (s : ℝ) :
    comparisonPath 1 1 Hhat (fun _ => 0) s = Hhat s := by
  simp [comparisonPath]

example (Hdot : ℝ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (a : ℝ) : driftIncrement Hdot a a = 0 := by
  ext p q; simp [driftIncrement]

/-! ### Weights -/

example (q : ℕ) : (0 : Fin 3 → ℕ) ∈ ordersUpTo q := by
  exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by simp, by simp [multiIndexAbs]⟩

example (K : Finset (Fin 3 → ℕ)) (γ h : ℕ → ℝ) (G : ℕ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) :
    weightMatrix ∅ K 2 γ h G = (4096 : ℂ) • 1 := by
  norm_num [weightMatrix]

example (γ h : ℕ → ℝ) (G : ℕ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (j : ℕ) :
    weightFrom (j + 1) j 1 γ h G = (1 : ℂ) • 1 := by
  simp [weightFrom, weightMatrix]

example (jfin qmax : ℕ) (γ h : ℕ → ℝ) (G : ℕ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) :
    weightFull jfin qmax 1 γ h G = weightMatrix (Finset.range (jfin + 1)) (ordersUpTo qmax) 1 γ h G := rfl

example (jfin qmax : ℕ) (γ h : ℕ → ℝ) (G : ℕ → Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) :
    weightRetained jfin qmax 1 γ h G = weightMatrix (Finset.range (jfin + 1)) (ordersUpTo (qmax - 3)) 1 γ h G := rfl

/-- The multiplier is `1` on the diagonal blocks. -/
example (Ψ : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (p : Pt × Fin 1) : fejerMultiplier 1 Ψ p p = Ψ p p := by
  simp [fejerMultiplier]

/-- Weak: the defining average. -/
example (Ψ : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (p q : Pt × Fin 1) :
    fejerAverage 1 Ψ p q = ∫ u : Fin 3 → ℝ,
      (fejerDensity u : ℂ) * ((starRingEnd ℂ) (fejerPhase 1 u p.1.1) * Ψ p q * fejerPhase 1 u q.1.1) := rfl

example (u : Fin 3 → ℝ) : fejerPhase 1 u 0 = 1 := by simp [fejerPhase]

/-! ### The count -/

example (c ε : Fin 3 → ℤ) : c ∈ orientedBox c ε 0 1 := by
  simp only [orientedBox, Finset.mem_image]
  exact ⟨0, by simp; rfl, by funext i; simp⟩

example (c ε : Fin 3 → ℤ) (m : Fin 3 → ℕ) :
    countCell c ε 1 m = orientedBox c ε (cellSide 1 • m) (cellSide 1) := rfl

example (c ε : Fin 3 → ℤ) : countCube c ε 1 = orientedBox c ε 0 (countCubeSide 1) := rfl
example (c ε : Fin 3 → ℤ) : cornerSubcube c ε 1 = orientedBox c ε 0 (cellSide 1 * ⌊(1 : ℝ) ^ (0.90 : ℝ) / (cellSide 1 : ℝ)⌋₊) :=
  rfl
example : countCubeSide 1 = 1 := by simp [countCubeSide, cellSide]
example : mCells 1 = 1 := by simp [mCells]
example : mRows 1 = 1 := by simp [mRows]

example : InCountRange 0 1 0 1 := by
  refine ⟨by simp, by simp, by simp⟩

example : CellsAdjacent ![0, 0, 0] ![1, 0, 0] := by
  simp [CellsAdjacent, Fin.sum_univ_three]

example : (⟨0, by simp⟩ : Pt) ∈ pairRegion Pt Pt ∅ 1 := by
  simp only [pairRegion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨0, by simp, by simp [supDist]⟩

example (Ω : Finset Pt) : Ω ⊆ regionPlus Ω := Finset.subset_union_left

example (Ω : Finset Pt) : sitesOf Ω ⊆ Pt := by
  intro y hy
  simp only [sitesOf, Finset.mem_map, Function.Embedding.coe_subtype] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact x.2

example (Y : Matrix (∅ : Finset (Fin 2)) (∅ : Finset (Fin 2)) ℂ) : padZero Y = 0 := by
  ext p q; simp [padZero]

/-- Weak: on the empty cube the local resolvent is the empty matrix and every clause is empty. -/
example (E : ℝ) (k : ℕ) (H : Matrix (E0 × Fin 1) (E0 × Fin 1) ℂ) : localResolvent H ∅ E k = 0 := by
  ext p; exact isEmptyElim p.1

/-- The prescribed set `{c}` at `k_* = 0` in the corner cube of side `1`. -/
example (c ε : Fin 3 → ℤ) : IsPrescribedSites c ε 1 0 {c} := by
  refine ⟨rfl, 0, ?_, ?_⟩
  · intro a ha t ht
    simp only [Finset.mem_singleton] at ha
    subst ha
    have : t = 0 := by omega
    subst this
    simp only [orientedBox, Finset.mem_image]
    exact ⟨0, by simp; rfl, by funext i; simp⟩
  · intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

/-- With no pivots (`p = 0`) the interpolation subtracts nothing: `w = w'`, `G' = G`. -/
example (η : ℝ) (G : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (A : Matrix (Fin 1) (Pt × Fin 1) ℂ) :
    interpRow η G A Fin.elim0 = (A * (((Real.sqrt η : ℝ) : ℂ) • G)) 0 := by
  ext a; simp [interpRow]

example (η : ℝ) (G : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (A : Matrix (Fin 1) (Pt × Fin 1) ℂ) :
    interpResolvent η G A Fin.elim0 = G := by
  ext a b; simp [interpResolvent]

example : cCut 0 1 = 1 := by simp [cCut]

example (x : Pt) : siteRowNorm (fun _ : Pt × Fin 1 => (1 : ℂ)) x = 1 := by simp [siteRowNorm]

example (x : Pt) : logRowSize 1 (fun _ : Pt × Fin 1 => (1 : ℂ)) x = 0 := by
  simp [logRowSize, siteRowNorm]

example : cMany 1 1 = 1 / 32 := by norm_num [cMany]

example : kthLargest ({(3 : ℕ)} : Finset ℕ) (fun n => (n : ℝ)) 1 = 3 := by
  simp [kthLargest]

example : IsBalanced (Λ := Pt) 1 Pt (fun _ : Pt × Fin 1 => (1 : ℂ)) Fin.elim0 := by
  intro x _ _ o; simp [siteRowNorm]

example (cdens ccut : ℝ) (w : Pt × Fin 1 → ℂ) :
    cellQuantile cdens ccut 0 w Fin.elim0 ∅ = 0 := by
  simp [cellQuantile, kthLargest]

example : pivotSites (fun _ : Fin 1 => ((⟨0, by simp⟩ : Pt), (0 : Fin 1))) = {⟨0, by simp⟩} := by
  simp [pivotSites]

/-- The largest (`k = 0`) value of `u_x` over the one non-pivot site of `{0}`, for `w ≡ 2`, `c_cut = 0`: `log 2`. -/
example : cellQuantile 0 0 0 (fun _ : Pt × Fin 1 => (2 : ℂ)) Fin.elim0 Pt = Real.log 2 := by
  have h : (Finset.univ.filter fun x : Pt => x.1 ∈ Pt ∧ x ∉ pivotSites (Fin.elim0 : Fin 0 → Pt × Fin 1)) =
      {⟨0, by simp⟩} := by
    ext x
    have hx : x = ⟨0, by simp⟩ := Subsingleton.elim _ _
    subst hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
    simp [pivotSites]
  rw [cellQuantile, h]
  simp [kthLargest, logRowSize, siteRowNorm]

end QD.M8
