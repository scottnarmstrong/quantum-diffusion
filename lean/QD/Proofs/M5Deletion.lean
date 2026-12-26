module

public import QD.Statements.M5.M5Deletion
public import QD.Statements.Background.CauchyInterlacing
public import QD.Lib.EigCount
public import QD.Lib.ImaginaryTools
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Proof of `QD.M5Deletion.Stmt` (Lemma 9.11, lemma 9.11)

On the span of the eigenvectors of the compression with eigenvalues `≥ λ`, extended by zero,
impose `u = 0` and `𝒴u = 0` on the deleted coordinates. There `𝒴°u = 𝒴u`, so the imaginary form is unchanged; the min-max
principle is read off the isometric interlacing.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.M5Deletion

open QD.Lib.ImaginaryTools

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- A matrix whose rows outside `I` vanish is the extension by zero of its rows in `I`. -/
lemma incl_mul_submatrix (I : Finset ι) (Z : Matrix ι κ ℂ) (hZ : ∀ a ∉ I, ∀ j, Z a j = 0) :
    incl I * Z.submatrix (Subtype.val : I → ι) id = Z := by
  refine Matrix.ext fun a j => ?_
  rw [Matrix.mul_apply]
  by_cases ha : a ∈ I
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp [incl, Matrix.one_apply]
    · intro b _ hb
      have : a ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [incl, this]
    · simp
  · rw [hZ a ha j]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : a ≠ b.1 := fun h => ha (h ▸ b.2)
    simp [incl, this]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma matImPart_sandwich (U : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) : matImPart (Uᴴ * A * U) = Uᴴ * matImPart A * U := by
  simp only [matImPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
/-- On inputs `Z` vanishing on `B` with outputs `𝒴Z` vanishing on `B`, the form of the resolvent is unchanged by deleting `B`. -/
lemma deleted_form {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (B : Finset ι) (Z : Matrix ι κ ℂ)
    (hZ : ∀ a ∈ B, ∀ j, Z a j = 0) (hY : ∀ a ∈ B, ∀ j, (matResolvent H z * Z) a j = 0) :
    (Z.submatrix (Subtype.val : (Bᶜ : Finset ι) → ι) id)ᴴ * deletedResolvent H z B *
      Z.submatrix (Subtype.val : (Bᶜ : Finset ι) → ι) id = Zᴴ * matResolvent H z * Z := by
  set X := Z.submatrix (Subtype.val : (Bᶜ : Finset ι) → ι) id with hX
  set V := (matResolvent H z * Z).submatrix (Subtype.val : (Bᶜ : Finset ι) → ι) id with hV
  have hEX : incl Bᶜ * X = Z :=
    incl_mul_submatrix _ Z fun a ha j => hZ a (by rwa [Finset.mem_compl, not_not] at ha) j
  have hEV : incl Bᶜ * V = matResolvent H z * Z :=
    incl_mul_submatrix _ _ fun a ha j => hY a (by rwa [Finset.mem_compl, not_not] at ha) j
  have hu : IsUnit (H - z • (1 : Matrix ι ι ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have hHc : (compress H Bᶜ).IsHermitian := hH.submatrix _
  have hc : IsUnit (compress H Bᶜ - z • (1 : Matrix (Bᶜ : Finset ι) (Bᶜ : Finset ι) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hHc hz)
  have hsub : compress H Bᶜ - z • 1 = (incl Bᶜ)ᴴ * (H - z • 1) * incl Bᶜ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, incl_conjTranspose_mul_incl,
      ← compress_eq]
  have hres : (compress H Bᶜ - z • 1) * V = X := by
    rw [hsub, Matrix.mul_assoc, hEV, Matrix.mul_assoc, matResolvent, Matrix.mul_nonsing_inv_cancel_left _ _ hu, ← hEX,
      ← Matrix.mul_assoc, incl_conjTranspose_mul_incl, Matrix.one_mul]
  have hdel : deletedResolvent H z B * X = V := by
    rw [deletedResolvent, matResolvent, ← hres, Matrix.nonsing_inv_mul_cancel_left _ _ hc]
  rw [Matrix.mul_assoc, hdel, Matrix.mul_assoc, ← hEV]
  conv_rhs => rw [← hEX]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (incl Bᶜ)ᴴ, incl_conjTranspose_mul_incl, Matrix.one_mul]

/-- The compression of a diagonal matrix with entries `≥ t` to orthonormal directions has its eigenvalues `≥ t`. -/
lemma le_eigenvalues_of_isometry {W : Matrix ι κ ℂ} (hW : Wᴴ * W = 1) {d : ι → ℝ} {t : ℝ} (hd : ∀ i, t ≤ d i)
    (hN : (Wᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * W).IsHermitian) (k : κ) : t ≤ hN.eigenvalues k := by
  have hps : (Wᴴ * Matrix.diagonal (fun i => ((d i - t : ℝ) : ℂ)) * W).PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i => by
      simpa only [Pi.zero_apply, Complex.zero_le_real, sub_nonneg] using hd i).conjTranspose_mul_mul_same W
  have hsplit : Wᴴ * Matrix.diagonal (fun i => ((d i - t : ℝ) : ℂ)) * W =
      Wᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * W - (t : ℂ) • 1 := by
    have : Matrix.diagonal (fun i => ((d i - t : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (d i : ℂ)) - (t : ℂ) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      simp only [Complex.ofReal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
  set v : κ → ℂ := ⇑(hN.eigenvectorBasis k) with hv
  have h1 : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, hv, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hN.eigenvectorBasis.orthonormal.1 k]
    norm_num
  have h2 := hps.re_dotProduct_nonneg v
  rw [hsplit, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h1,
    map_sub] at h2
  rw [hN.eigenvalues_eq k]
  simpa using h2

/-- If the `d`-th largest eigenvalue is at least `t`, then at least `d` eigenvalues are. -/
lemma le_eigCountAtLeast {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {t : ℝ} {d : ℕ} (hd : d ≤ Fintype.card ι)
    (h : t ≤ eigDesc A d) (h1 : 1 ≤ d) : d ≤ eigCountAtLeast A t := by
  classical
  unfold eigCountAtLeast
  refine (Finset.card_range d).symm.le.trans (Finset.card_le_card fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, h.trans ?_⟩
  rw [eigDesc, eigDesc, dite_eq_left ⟨hA, h1, hd⟩, dite_eq_left ⟨hA, Nat.le_add_left 1 j, by omega⟩]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))

theorem proof : QD.CauchyInterlacing.Stmt → QD.M5Deletion.Stmt := by
  intro hI ι _ _ H hH z hz A B lam q hq
  set Y := matResolvent H z with hYdef
  have hC : (compress (matImPart Y) A).IsHermitian := (isHermitian_matImPart Y).submatrix _
  obtain ⟨S, hS, hSq⟩ := Finset.exists_subset_card_eq (hq.trans (QD.Lib.EigCount.eigCountAtLeast_le_card_filter hC lam))
  have hlam : ∀ i : S, lam ≤ hC.eigenvalues i.1 := fun i => (Finset.mem_filter.1 (hS i.2)).2
  set U : Matrix A A ℂ := (hC.eigenvectorUnitary : Matrix A A ℂ) with hU
  set V : Matrix A S ℂ := U.submatrix id Subtype.val with hVdef
  have hUV : U * incl S = V := by
    refine Matrix.ext fun a b => ?_
    simp [hVdef, incl, Matrix.mul_apply, Matrix.one_apply]
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hVV : Vᴴ * V = 1 := by
    rw [← hUV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, incl_conjTranspose_mul_incl]
  have hVCV : Vᴴ * compress (matImPart Y) A * V = Matrix.diagonal fun i : S => (hC.eigenvalues i.1 : ℂ) := by
    have h : Uᴴ * compress (matImPart Y) A * U = Matrix.diagonal fun a => (hC.eigenvalues a : ℂ) := by
      have h := hC.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at h
      exact h
    have h' : Vᴴ * compress (matImPart Y) A * V = (incl S)ᴴ * (Uᴴ * compress (matImPart Y) A * U) * incl S := by
      rw [← hUV, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h', h, ← compress_eq]
    exact Matrix.submatrix_diagonal _ _ Subtype.val_injective
  set Z₀ : Matrix ι S ℂ := incl A * V with hZ₀
  let L : EuclideanSpace ℂ S →ₗ[ℂ] ((A ∩ B : Finset ι) → ℂ) × (B → ℂ) :=
    (LinearMap.prod (Z₀.submatrix Subtype.val id).mulVecLin ((Y * Z₀).submatrix Subtype.val id).mulVecLin).comp
      (WithLp.linearEquiv 2 ℂ (S → ℂ)).toLinearMap
  set d := Module.finrank ℂ (LinearMap.ker L) with hd
  have hdim : q ≤ d + B.card + (A ∩ B).card := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe] at h2
    rw [finrank_euclideanSpace, Fintype.card_coe] at h1
    omega
  refine hdim.trans (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
  rcases Nat.eq_zero_or_pos d with h0 | hd1
  · omega
  let b := stdOrthonormalBasis ℂ (LinearMap.ker L)
  set W : Matrix S (Fin d) ℂ := Matrix.of fun i j => (b j : EuclideanSpace ℂ S) i with hWdef
  have hW : Wᴴ * W = 1 := by
    refine Matrix.ext fun j k => ?_
    have h := orthonormal_iff_ite.1 b.orthonormal j k
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  set Z : Matrix ι (Fin d) ℂ := Z₀ * W with hZ
  have hker : ∀ j, (∀ a : (A ∩ B : Finset ι), Z a.1 j = 0) ∧ ∀ a : B, (Y * Z) a.1 j = 0 := by
    intro j
    have h : L (b j : EuclideanSpace ℂ S) = 0 := (b j).2
    refine ⟨fun a => congrFun (congrArg Prod.fst h) a, fun a => ?_⟩
    rw [hZ, ← Matrix.mul_assoc]
    exact congrFun (congrArg Prod.snd h) a
  have hZA : ∀ a ∉ A, ∀ j, Z a j = 0 := by
    intro a ha j
    rw [hZ, hZ₀, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : a ≠ c.1 := fun h => ha (h ▸ c.2)
    simp [incl, this]
  have hZB : ∀ a ∈ B, ∀ j, Z a j = 0 := by
    intro a ha j
    by_cases haA : a ∈ A
    · exact (hker j).1 ⟨a, Finset.mem_inter.2 ⟨haA, ha⟩⟩
    · exact hZA a haA j
  have hform := deleted_form hH hz B Z hZB fun a ha j => (hker j).2 ⟨a, ha⟩
  set X₀ := Z.submatrix (Subtype.val : (Bᶜ : Finset ι) → ι) id with hX₀
  set A' : Finset (Bᶜ : Finset ι) := A.subtype (· ∈ Bᶜ) with hA'
  set X := X₀.submatrix (Subtype.val : A' → (Bᶜ : Finset ι)) id with hXdef
  have hFX : incl A' * X = X₀ := incl_mul_submatrix _ _ fun a ha j =>
    hZA a.1 (fun h => ha (Finset.mem_subtype.2 h)) j
  have hEX : incl Bᶜ * X₀ = Z :=
    incl_mul_submatrix _ Z fun a ha j => hZB a (by rwa [Finset.mem_compl, not_not] at ha) j
  have hZZ : Zᴴ * Z = 1 := by
    rw [hZ, hZ₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (incl A)ᴴ, incl_conjTranspose_mul_incl, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.one_mul, hW]
  have hXX : Xᴴ * X = 1 := by
    have h1 : Xᴴ * X = X₀ᴴ * X₀ := by
      rw [← hFX, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (incl A')ᴴ, incl_conjTranspose_mul_incl,
        Matrix.one_mul]
    have h2 : X₀ᴴ * X₀ = Zᴴ * Z := by
      rw [← hEX, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (incl Bᶜ)ᴴ, incl_conjTranspose_mul_incl,
        Matrix.one_mul]
    rw [h1, h2, hZZ]
  set C' := compress (matImPart (deletedResolvent H z B)) A' with hC'def
  have hC' : C'.IsHermitian := (isHermitian_matImPart _).submatrix _
  have hN : Xᴴ * C' * X = Wᴴ * Matrix.diagonal (fun i : S => (hC.eigenvalues i.1 : ℂ)) * W := by
    have h1 : Xᴴ * C' * X = X₀ᴴ * matImPart (deletedResolvent H z B) * X₀ := by
      rw [hC'def, compress_eq A', ← hFX, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, ← matImPart_sandwich, hform, matImPart_sandwich, ← hVCV, compress_eq A (matImPart Y), hZ, hZ₀,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, hYdef]
  have hNh : (Wᴴ * Matrix.diagonal (fun i : S => (hC.eigenvalues i.1 : ℂ)) * W).IsHermitian :=
    hN ▸ Matrix.isHermitian_conjTranspose_mul_mul X hC'
  have hlow : lam ≤ eigDesc (Xᴴ * C' * X) d := by
    rw [hN, eigDesc, dite_eq_left ⟨hNh, hd1, (Fintype.card_fin d).ge⟩]
    have h := le_eigenvalues_of_isometry hW hlam hNh
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h
  have hdA : d ≤ Fintype.card A' := by
    have h1 := Matrix.rank_mul_le_right Xᴴ X
    rw [hXX, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans X.rank_le_card_height
  have hint := ((hI A' (Fin d) C' hC').1 X hXX d hd1 (Fintype.card_fin d).ge).2
  exact le_eigCountAtLeast hC' hdA (hlow.trans hint) hd1

end QD.M5Deletion
