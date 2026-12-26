module

public import QD.Proofs.M14Exterior.Frames
public import QD.Lib.SchurComplement
public import QD.Lib.ImPartSandwich

/-!
# Lemma 19.6, Step 4: a count passes to a minor

Source: ("the count of Step 3 with `𝒜` a singleton passes to the remaining coordinates with a loss
of at most four dimensions, by imposing zero input and output on the deleted coordinates as in Step 2"). Let `V` be `q`
orthonormal eigenvectors of `(Im G)_{XX}` with eigenvalues at least `τ`. Deleting the coordinates `D`, the compression of
`Im G'` (`G'` the resolvent of the minor) to the remaining coordinates `K` of `X` is at least `τ` on `q - 2|D|` orthonormal
vectors: on vectors `f` of the span of `V` with `f_D = 0` and `(G f)_D = 0` the two quadratic forms agree.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.ImaginaryTools QD.Lib.ImPartSandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of `X` that survive the deletion of `D`. -/
def keptOf (D X : Finset ι) : Finset (Dᶜ : Finset ι) :=
  Finset.univ.filter fun r => (r : ι) ∈ X

lemma projOn_mul_of {m : Type*} (K : Finset ι) (Y : Matrix ι m ℂ) (h : ∀ i, i ∉ K → ∀ j, Y i j = 0) :
    projOn K * Y = Y := by
  ext i j
  by_cases hi : i ∈ K
  · simp [projOn, Matrix.diagonal_mul, hi]
  · simp [projOn, Matrix.diagonal_mul, hi, h i hi j]

omit [Fintype ι] in
lemma incl_mul_apply_of_notMem {m : Type*} (X : Finset ι) (Y : Matrix X m ℂ) {i : ι} (hi : i ∉ X) (j : m) :
    (incl X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : i ≠ (k : ι) := fun e => hi (e ▸ k.2)
  simp [incl, this]

/-- With `G F` vanishing on `D` and `F` vanishing on `D`, the minor's resolvent acts on `F` as `G` does. -/
lemma resolvent_minor_mul {m : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (D : Finset ι)
    (F : Matrix ι m ℂ) (hGF : ∀ i ∈ D, ∀ j, (matResolvent H z * F) i j = 0) :
    matResolvent (compress H Dᶜ) z * ((incl Dᶜ)ᴴ * F) = (incl Dᶜ)ᴴ * (matResolvent H z * F) := by
  set E := incl (Dᶜ : Finset ι) with hE
  have hEE : Eᴴ * E = 1 := incl_conjTranspose_mul_incl _
  have hP : E * Eᴴ * (matResolvent H z * F) = matResolvent H z * F := by
    rw [hE, incl_mul_conjTranspose]
    refine projOn_mul_of _ _ fun i hi j => hGF i ?_ j
    simpa using hi
  have hc : (compress H Dᶜ).IsHermitian := by
    rw [compress_eq]
    simpa [Matrix.mul_assoc] using Matrix.isHermitian_conjTranspose_mul_mul (incl (Dᶜ : Finset ι)) hH
  have hA' : compress H Dᶜ - z • (1 : Matrix _ _ ℂ) = Eᴴ * (H - z • 1) * E := by
    rw [compress_eq, ← hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEE]
  have hu := (QD.Lib.SchurComplement.isUnit_sub_smul hc hz)
  have hu' := (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have h1 : (compress H Dᶜ - z • (1 : Matrix _ _ ℂ)) * (Eᴴ * (matResolvent H z * F)) = Eᴴ * F := by
    rw [hA', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc E, hP, matResolvent,
      ← Matrix.mul_assoc (H - z • 1), Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu'),
      Matrix.one_mul]
  rw [← h1, ← Matrix.mul_assoc, matResolvent, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
    Matrix.one_mul]

/-- **The count passes to the minor.** -/
lemma exists_minor_frame {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (D X : Finset ι) {q p : ℕ}
    (hp : 2 * D.card ≤ p) (hpq : p ≤ q) (V : Matrix X (Fin q) ℂ) (hV : Vᴴ * V = 1) (d : Fin q → ℝ) {τ : ℝ}
    (hd : ∀ i, τ ≤ d i) (hAV : compress (matImPart (matResolvent H z)) X * V = V * Matrix.diagonal fun i => (d i : ℂ)) :
    ∃ W : Matrix (keptOf D X) (Fin (q - p)) ℂ, Wᴴ * W = 1 ∧
      (Wᴴ * compress (matImPart (matResolvent (compress H Dᶜ) z)) (keptOf D X) * W - (τ : ℂ) • 1).PosSemidef := by
  set G := matResolvent H z with hG
  set G' := matResolvent (compress H Dᶜ) z with hG'
  set E := incl (Dᶜ : Finset ι) with hE
  set EX := incl X with hEX
  set K := keptOf D X with hK
  have hEE : Eᴴ * E = 1 := incl_conjTranspose_mul_incl _
  have hEXEX : EXᴴ * EX = 1 := incl_conjTranspose_mul_incl _
  set C : Matrix (D ⊕ D) (Fin q) ℂ :=
    Matrix.of fun s j => Sum.elim (fun a : D => (EX * V) a j) (fun a : D => (G * EX * V) a j) s with hC
  have hcard : Fintype.card (D ⊕ D) ≤ p := by
    rw [Fintype.card_sum, Fintype.card_coe]
    omega
  obtain ⟨T, hT, hCT⟩ := exists_isometry_ker C hcard hpq
  set Ft := EX * V * T with hFt
  have hFtD : ∀ i ∈ D, ∀ j, Ft i j = 0 := by
    intro i hi j
    have h := congrFun (congrFun hCT (Sum.inl ⟨i, hi⟩)) j
    simpa [hC, Matrix.mul_apply, hFt] using h
  have hGFt : ∀ i ∈ D, ∀ j, (G * Ft) i j = 0 := by
    intro i hi j
    have e : (G * Ft) i j = (C * T) (Sum.inr ⟨i, hi⟩) j := by
      rw [hFt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      rfl
    rw [e, hCT]
    rfl
  have hPF : E * (Eᴴ * Ft) = Ft := by
    rw [← Matrix.mul_assoc, hE, incl_mul_conjTranspose]
    refine projOn_mul_of _ _ fun i hi j => hFtD i ?_ j
    simpa using hi
  have hPF' : Ftᴴ * (E * Eᴴ) = Ftᴴ := by
    have h := congrArg Matrix.conjTranspose hPF
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h
    exact h
  set F := Eᴴ * Ft with hF
  have hmin : G' * F = Eᴴ * (G * Ft) := resolvent_minor_mul hH hz D Ft hGFt
  -- the quadratic form of `Im G'` on `F` is that of `Im G` on `Ft`
  have hform : Fᴴ * matImPart G' * F = Ftᴴ * matImPart G * Ft := by
    rw [← matImPart_sandwich, ← matImPart_sandwich, Matrix.mul_assoc, hmin, ← Matrix.mul_assoc, hF,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Ftᴴ, hPF',
      ← Matrix.mul_assoc]
  have hFF : Fᴴ * F = 1 := by
    rw [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hPF, hFt,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc EXᴴ, hEXEX, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hT]
  have hFtA : Ftᴴ * matImPart G * Ft = Tᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * T := by
    have e : Ftᴴ * matImPart G * Ft = Tᴴ * (Vᴴ * (compress (matImPart G) X * V)) * T := by
      rw [compress_eq, hFt]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rfl
    rw [e, hAV, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  -- the rows of `F` outside `K` vanish
  have hFK : projOn K * F = F := by
    refine projOn_mul_of _ _ fun r hr j => ?_
    have hrX : (r : ι) ∉ X := by simpa [hK, keptOf] using hr
    have e : F r j = Ft r j := by
      simp [hF, hE, incl, Matrix.mul_apply, Matrix.one_apply]
    rw [e, hFt, Matrix.mul_assoc]
    exact incl_mul_apply_of_notMem X _ hrX j
  set W := (incl K)ᴴ * F with hW
  have hIW : incl K * W = F := by
    rw [hW, ← Matrix.mul_assoc, incl_mul_conjTranspose, hFK]
  have hKK : (incl K)ᴴ * incl K = 1 := incl_conjTranspose_mul_incl _
  refine ⟨W, ?_, ?_⟩
  · have e : Wᴴ * W = (incl K * W)ᴴ * (incl K * W) := by
      rw [Matrix.conjTranspose_mul (incl K) W, Matrix.mul_assoc, ← Matrix.mul_assoc (incl K)ᴴ, hKK, Matrix.one_mul]
    rw [e, hIW, hFF]
  · have e : Wᴴ * compress (matImPart G') K * W - (τ : ℂ) • 1 =
        Tᴴ * Matrix.diagonal (fun i => ((d i - τ : ℝ) : ℂ)) * T := by
      have e1 : Wᴴ * compress (matImPart G') K * W = (incl K * W)ᴴ * matImPart G' * (incl K * W) := by
        rw [compress_eq]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have e2 : Matrix.diagonal (fun i => ((d i - τ : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (d i : ℂ)) - (τ : ℂ) • 1 := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
        congr 1
        funext i
        push_cast
        ring
      rw [e1, hIW, hform, hFtA, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hT]
    rw [e]
    refine Matrix.PosSemidef.conjTranspose_mul_mul_same (Matrix.PosSemidef.diagonal fun i => ?_) T
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hd i))

end QD.M14Exterior
