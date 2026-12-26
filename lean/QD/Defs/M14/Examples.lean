module

public import QD.Defs.M14.Exterior

/-!
# Examples for the definitions of `QD.Defs.M14` (§19)

* `e₁ ∈ 𝒮_1(0)` and `e₁ ∈ 𝖢⁺` for `l = 0`; `0 ∈ 𝒮_0(0)`.
* The zero matrix has the first two properties of `IsShellSetting` (Hermitian, range one); its essential self-adjointness is not
  proved here (weak: it needs the closure of `hamOp 0`).
* `P_{∂𝖢}` and the extension to `𝖢⁺` at the centre (`l = 0`); `w_{l+2} = 0` and `p(0) = w₀` for the shell coefficients.
* `matCompress`, `cubeToMat` on the zero matrix; `ℛ` loads `i u` on the outer shell; the hopping block of the zero matrix.
* `ShellBounds` at `M = 0` (no orbitals; every matrix is empty) for the zero calculus (weak: a nondegenerate example needs the
  spectral calculus of a lattice operator with a spectral density).
* `leastSingularValue` of a matrix with an empty input index is `0` (weak); `z_* = QD.scalarShift J E` (C4) has real part
  `E + J^{-2} Re m_sc(E + iJ^{-10})`; `G^e` written with C2's `QD.deletedResolvent` at `z_*`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ComplexOrder

namespace QD.M14Examples

/-- The coordinate vector `e₁` lies on the shell `𝒮_1` about the origin. -/
example : coordVec 0 ∈ shellSet 0 1 := by
  simp only [shellSet, Finset.mem_filter, Finset.mem_Icc, sub_zero]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> simp [coordVec]
  · fin_cases i <;> simp [coordVec]
  · simp [Site.norm1, coordVec, Fin.sum_univ_three]

example : (0 : Site) ∈ shellSet 0 0 :=
  Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_of_eq (by ext; simp), le_of_eq (by ext; simp)⟩, by simp [Site.norm1]⟩

/-- `e₁` lies in `𝖢⁺ = shellBall 0 1` for `l = 0`. -/
example : coordVec 0 ∈ shellBall 0 1 := by
  simp only [shellBall, Finset.mem_filter, Finset.mem_Icc, sub_zero]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> simp [coordVec]
  · fin_cases i <;> simp [coordVec]
  · simp [Site.norm1, coordVec, Fin.sum_univ_three]

/-- The zero matrix is Hermitian and of range one (weak: essential self-adjointness not shown). -/
example (M : ℕ) : (∀ a b, (0 : Mat M) a b = star ((0 : Mat M) b a)) ∧
    ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → (0 : Mat M) a b = 0 :=
  ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩

example (M : ℕ) (S T : Finset Site) : matCompress (0 : Mat M) S T = 0 := rfl

example (M : ℕ) (Λ : Finset Site) : cubeToMat (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  ext a b
  simp [cubeToMat]

/-- `ℛ` puts `i` on the diagonal entries between the outer shell and its copy in `𝖢⁺`. -/
example (M : ℕ) (H : Mat M) (x₀ : Site) (l : ℕ) (a : shellBall x₀ (l + 1) × Fin M) (b : shellSet x₀ l × Fin M)
    (h : a.1.1 = b.1.1 ∧ a.2 = b.2) : shellLoad H x₀ l a b = I := by
  simp [shellLoad, h]

example (M : ℕ) (Λ : Finset Site) (x₀ : Site) (k : ℕ) :
    hoppingBlock (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x₀ k = 0 := by
  ext a b
  simp [hoppingBlock, matCompress, cubeToMat]

/-- Weak: with no orbitals (`M = 0`) every matrix is empty and the zero calculus satisfies the shell bounds. -/
example (x₀ : Site) (l : ℕ) (K : ℝ) (hK : 0 ≤ K) (𝒥 : Set ℝ) :
    ShellBounds (M := 0) 0 (fun _ => 0) x₀ l K 𝒥 := by
  refine ⟨fun _ => 0, ⟨?_, ?_, fun s _ => ⟨?_, ?_⟩⟩, ⟨?_, fun s _ => ⟨?_, ?_⟩, ?_⟩, fun s _ => ?_⟩
  · simpa [matOpNorm, Subsingleton.elim (matCompress (0 : Mat 0) _ _) 0] using hK
  · intro k _ u
    simp [vecNorm2, Subsingleton.elim u 0]
  · exact isUnit_of_subsingleton _
  · simpa [matOpNorm, Subsingleton.elim (ballMatrix (0 : Mat 0) x₀ l (s : ℂ))⁻¹ 0] using hK
  · have h : 𝒥.indicator (fun _ : ℝ => (0 : Matrix (shellBall x₀ (l + 1) × Fin 0) (shellBall x₀ (l + 1) × Fin 0) ℂ)) =
        fun _ => 0 := by
      ext s : 1
      simp [Set.indicator]
    rw [h]
    exact measurable_const
  · exact Matrix.PosSemidef.zero
  · simpa [matOpNorm] using hK
  · intro v v' B _ _
    simp
  · rw [Subsingleton.elim ((shellLoad (0 : Mat 0) x₀ l)ᴴ * 0 * shellLoad 0 x₀ l - ((K⁻¹ : ℝ) : ℂ) • 1) 0]
    exact Matrix.PosSemidef.zero

/-- Weak: for an empty input index the least singular value is `0` (the infimum over the empty sphere). -/
example (A : Matrix (Fin 1) (Fin 0) ℂ) : leastSingularValue A = 0 := by
  have : IsEmpty {u : Fin 0 → ℂ // vecNorm2 u = 1} := ⟨fun u => by simpa [vecNorm2] using u.2⟩
  simp [leastSingularValue]

example (J E : ℝ) : (scalarShift J E).re = E + J ^ (-2 : ℝ) * (scStieltjes (E + I * ((J ^ (-10 : ℝ) : ℝ) : ℂ))).re := by
  simp only [scalarShift, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
  ring

/-- `G^e` (§19.2) is C2's deleted resolvent of `H' = H^{Λ'}_{s_J}` at `z_*`, deleting the orbitals of the sites of `𝖢`. -/
example {M : ℕ} (Λ' C : Finset Site) (H' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (J E : ℝ) :
    deletedResolvent H' (scalarShift J E) (orbitalsOf M (Finset.univ.filter fun x : Λ' => x.1 ∈ C)) =
      matResolvent (compress H' (orbitalsOf M (Finset.univ.filter fun x : Λ' => x.1 ∈ C))ᶜ) (scalarShift J E) :=
  rfl

/-- `P_{∂𝖢}` and the extension to `𝖢⁺` are the identity on the orbitals of the centre (`l = 0`, `𝖢 = ∂𝖢 = {0}`). -/
example (h₀ : (0 : Site) ∈ shellSet 0 0) (h₁ : (0 : Site) ∈ shellBall 0 0) (h₂ : (0 : Site) ∈ shellBall 0 1) :
    ballToBoundary (M := 1) 0 0 (⟨0, h₀⟩, 0) (⟨0, h₁⟩, 0) = 1 ∧ ballToPlus (M := 1) 0 0 (⟨0, h₂⟩, 0) (⟨0, h₁⟩, 0) = 1 := by
  simp [ballToBoundary, ballToPlus]

/-- The shell coefficients vanish beyond `l + 1`, and the shell polynomial at `θ = 0` is `w₀`. -/
example (M : ℕ) (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) :
    shellCoeff H x₀ l E δ ψ (l + 2) = 0 ∧ shellPoly H x₀ l E δ ψ 0 = shellCoeff H x₀ l E δ ψ 0 := by
  refine ⟨by simp [shellCoeff], ?_⟩
  simp [shellPoly, Finset.sum_range_succ']

end QD.M14Examples
