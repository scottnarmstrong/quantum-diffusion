module

public import QD.Proofs.Rowslattice.Interp
public import QD.Proofs.Rowslattice.CubeQ
public import QD.Proofs.Rowslattice.CubeNear
public import QD.Proofs.Rowslattice.ConfMesh

/-!
# Proposition 18.2, piece (b): the observed quantity at every point from the mesh (deterministic)

proof of Proposition 18.2 (Step 3). On a matrix `h` of `goodSet` for the mesh `meshQ` over the energy mesh
`energyMesh a b r`, at every energy `E ∈ [a, b]`, every pair of (18.1), every listed test and all sites of `S`, the
observed quantity `r⁻²[G(z₂) f_r G(z₁)]_{xy} - Ψ [Im G]_{xy}(E + i0)` is bounded by the sum of the mesh errors:
* the nearest mesh energy `E'` (`exists_mem_energyMesh_near`) and the nearest mesh pair `w₁, w₂` at `E'` (`exists_mesh_pair_near`),
  taken in the upper half-plane and signed back as `z₁, z₂` are;
* `observed_sub_le` with the four changes: the spectral parameters (`matOpNorm_prodBlk_sub_le`), the coefficient (a hypothesis
  `hκ`, the derivative bounds of x.rows-continuum), the energy (`imBlk_sub_le`) and the boundary values (`imBlk_sub_boundary_le`),
  the imaginary block at `E'` being bounded through the boundary blocks given at every energy (`hlag`, from x.lag-event).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The sign of a spectral parameter (`true` for the upper half-plane). -/
noncomputable def upOf (z : ℂ) : Bool := decide (0 < z.im)

/-- The upper representative of a spectral parameter (`z` or `z̄`). -/
noncomputable def upperOf (z : ℂ) : ℂ := M13.signedParam (upOf z) z

lemma upperOf_re (z : ℂ) : (upperOf z).re = z.re := by
  unfold upperOf M13.signedParam
  split_ifs <;> simp

lemma upperOf_im (z : ℂ) : (upperOf z).im = |z.im| := by
  unfold upperOf M13.signedParam upOf
  by_cases h : 0 < z.im
  · simp [h, abs_of_pos h]
  · simp [h, abs_of_nonpos (not_lt.1 h)]

lemma signedParam_upperOf (z : ℂ) : M13.signedParam (upOf z) (upperOf z) = z := by
  unfold upperOf M13.signedParam
  split_ifs <;> simp

lemma norm_signedParam_sub (up : Bool) (a b : ℂ) :
    ‖M13.signedParam up a - M13.signedParam up b‖ = ‖a - b‖ := by
  unfold M13.signedParam
  split_ifs
  · rfl
  · rw [← map_sub, Complex.norm_conj]

lemma norm_sub_le_re_im (a b : ℂ) : ‖a - b‖ ≤ |a.re - b.re| + |a.im - b.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (a - b)
  simpa using h

/-- **Piece (b)**: on `goodSet` for the mesh, the observed quantity at an arbitrary point is bounded by the mesh errors. -/
lemma observed_le_of_goodSet {h : Mat M} {r J ν₁ a b η₀ ε δ ηl F e₂ K Lb : ℝ} {S W : Finset Site}
    {Lf : List (R3 → ℝ)} {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h ∈ goodSet M (meshQ r J ν₁ (energyMesh a b r) S W Lf Dof) ((r ^ 2)⁻¹) η₀ ε a b δ S)
    (hr : 2 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁) (hab : a ≤ b) (hη₀ : 0 < η₀)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    {E : ℝ} (hE : E ∈ Set.Icc a b) {z₁ z₂ : ℂ} {η : ℝ} (hη : 0 < η) (hz₁ : |z₁.im| = η) (hz₂ : |z₂.im| = η)
    (hp : r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ J ^ ν₁) (hη₁ : J ^ (-ν₁) ≤ r ^ 2 * η) (hη₂ : r ^ 2 * η ≤ J ^ ν₁)
    (hηl : 0 < ηl) (hηl' : ηl + (r ^ 20)⁻¹ ≤ η)
    {f : R3 → ℝ} (hf : f ∈ Lf) (hfF : ∀ w, ‖(((sampleScaled r f w : ℝ)) : ℂ)‖ ≤ F)
    (hW : ∀ w ∉ W, (((sampleScaled r f w : ℝ)) : ℂ) = 0)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) {Ψ : ℂ} (hΨ : ‖Ψ‖ ≤ K)
    (hκ : ∀ E' ∈ Set.Icc a b, |E - E'| ≤ (r ^ 10)⁻¹ → ∀ w₁ w₂ : ℂ, 0 < w₁.im → w₁.im = w₂.im →
      |w₁.im - η| ≤ (r ^ 20)⁻¹ → |w₁.re - z₁.re| ≤ (r ^ 20)⁻¹ → |w₂.re - z₂.re| ≤ (r ^ 20)⁻¹ →
      ‖rowSolutionPair (Dof E') r (M13.signedParam (upOf z₁) w₁) (M13.signedParam (upOf z₂) w₂) f (r⁻¹ • Site.toE x) -
        Ψ‖ ≤ e₂)
    (he₂ : 0 ≤ e₂)
    (hlag : ∀ E' ∈ Set.Icc a b, ∃ B₁ B₂ : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E' x y B₁ ∧
      IsBoundaryBlock Φ E' y x B₂ ∧ matOpNorm ((2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) ≤ Lb)
    {Bxy Byx : Matrix (Fin M) (Fin M) ℂ} (hBxy : IsBoundaryBlock Φ E x y Bxy) (hByx : IsBoundaryBlock Φ E y x Byx) :
    matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
        siteMultiplier M (fun w => (((sampleScaled r f w : ℝ)) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
        Ψ • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
      ε + (r ^ 2)⁻¹ * (M * ((W.card * M : ℝ) * (F * ((4 * (r ^ 20)⁻¹) * (ηl⁻¹ ^ 3))))) + e₂ * (Lb + δ) +
        K * (M * ((r ^ 10)⁻¹ * (η₀⁻¹ * η₀⁻¹))) + K * δ := by
  obtain ⟨g, hmesh, hbd⟩ := hh
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans hΨ
  -- the nearest mesh energy and mesh pair
  obtain ⟨E', hE'm, hEE'⟩ := exists_mem_energyMesh_near hr0 hE
  have hE'ab : E' ∈ Set.Icc a b := mem_Icc_of_mem_grid hab (by positivity) hE'm
  set u₁ := upperOf z₁
  set u₂ := upperOf z₂
  have hp' : r ^ 2 * (|u₁.re - E| + |u₂.re - E|) ≤ J ^ ν₁ := by
    simpa only [u₁, u₂, upperOf_re] using hp
  obtain ⟨e, he, heη, heη', w₁, hw₁, w₂, hw₂, hw₁i, hw₂i, hw₁r, hw₂r, hwre⟩ :=
    exists_mesh_pair_near hr hJ hν₁ hEE' hp' hη₁ hη₂
  rw [upperOf_re] at hw₁r hw₂r
  set q := meshDatumOf r W Dof E' w₁ w₂ (upOf z₁) (upOf z₂) f x y with hqdef
  have hq : MeshOk ((r ^ 2)⁻¹) η₀ ε q h :=
    hmesh q (mem_meshQ hE'm he heη hw₁ hw₂ hwre (upOf z₁) (upOf z₂) hf hx hy)
  -- the imaginary parts
  have hηle : ηl ≤ e.2.1 := by
    have := (abs_le.1 heη').1
    linarith
  have hz₁0 : z₁.im ≠ 0 := fun k => by rw [k, abs_zero] at hz₁; exact hη.ne' hz₁.symm
  have hz₂0 : z₂.im ≠ 0 := fun k => by rw [k, abs_zero] at hz₂; exact hη.ne' hz₂.symm
  have him_sp : ∀ (up : Bool) (w : ℂ), |(M13.signedParam up w).im| = |w.im| := fun up w => by
    unfold M13.signedParam
    split_ifs <;> simp
  have hηlη : ηl ≤ η := by have : (0 : ℝ) < (r ^ 20)⁻¹ := by positivity
                           linarith
  -- the block of the target is `prodBlk`
  have hmult := prodBlk_eq g hΦ hz₂0 hz₁0 hfF hW x y
  have hdist : ∀ (z w : ℂ), |w.re - z.re| ≤ (r ^ 20)⁻¹ → w.im = e.2.1 → |z.im| = η →
      ‖z - M13.signedParam (upOf z) w‖ ≤ 2 * (r ^ 20)⁻¹ := fun z w h1 h2 h3 => by
    have e1 : ‖z - M13.signedParam (upOf z) w‖ =
        ‖M13.signedParam (upOf z) (upperOf z) - M13.signedParam (upOf z) w‖ := by rw [signedParam_upperOf]
    rw [e1, norm_signedParam_sub]
    refine (norm_sub_le_re_im _ _).trans ?_
    rw [upperOf_re, upperOf_im, h3, h2, abs_sub_comm, abs_sub_comm η]
    linarith
  have hprod : matOpNorm (prodBlk z₂ z₁ q.W q.g q.x q.y h - prodBlk q.z₂ q.z₁ q.W q.g q.x q.y h) ≤
      M * ((W.card * M : ℝ) * (F * ((4 * (r ^ 20)⁻¹) * (ηl⁻¹ ^ 3)))) := by
    have k := matOpNorm_prodBlk_sub_le (z₂ := z₂) (z₁ := z₁) (z₂' := q.z₂) (z₁' := q.z₁) g hηl
      (hz₂ ▸ hηlη) (hz₁ ▸ hηlη)
      (by change ηl ≤ |(M13.signedParam (upOf z₂) w₂).im|; rw [him_sp, hw₂i, abs_of_pos heη]; exact hηle)
      (by change ηl ≤ |(M13.signedParam (upOf z₁) w₁).im|; rw [him_sp, hw₁i, abs_of_pos heη]; exact hηle)
      hfF W x y
    refine k.trans ?_
    have hF : 0 ≤ F := (norm_nonneg _).trans (hfF 0)
    have d₂ := hdist z₂ w₂ hw₂r hw₂i hz₂
    have d₁ := hdist z₁ w₁ hw₁r hw₁i hz₁
    gcongr
    change ‖z₂ - M13.signedParam (upOf z₂) w₂‖ + ‖z₁ - M13.signedParam (upOf z₁) w₁‖ ≤ 4 * (r ^ 20)⁻¹
    linarith
  -- the coefficient
  have hκq : ‖q.κ - Ψ‖ ≤ e₂ :=
    hκ E' hE'ab hEE' w₁ w₂ (hw₁i ▸ heη) (hw₁i.trans hw₂i.symm) (by rw [hw₁i]; exact heη') hw₁r hw₂r
  -- the imaginary block at `E'`
  have him : matOpNorm (imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ Lb + δ := by
    obtain ⟨B₁, B₂, h₁, h₂, hL⟩ := hlag E' hE'ab
    have k := imBlk_sub_boundary_le g hΦ hab hη₀ hbd hx hy hE'ab h₁ h₂
    rw [matOpNorm_eq_norm'] at k hL ⊢
    calc ‖imBlk ((E' : ℂ) + (η₀ : ℂ) * Complex.I) x y h‖
        = ‖(imBlk ((E' : ℂ) + (η₀ : ℂ) * Complex.I) x y h - (2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) +
            (2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)‖ := by rw [sub_add_cancel]
      _ ≤ δ + Lb := (norm_add_le _ _).trans (add_le_add k hL)
      _ = Lb + δ := add_comm _ _
  -- the energy
  have hEn : matOpNorm (imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h -
      imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ M * ((r ^ 10)⁻¹ * (η₀⁻¹ * η₀⁻¹)) := by
    refine (imBlk_sub_le g hη₀ E' E x y).trans ?_
    rw [abs_sub_comm]
    gcongr
  have hB := imBlk_sub_boundary_le g hΦ hab hη₀ hbd hx hy hE hBxy hByx
  have k := observed_sub_le hq hprod hκq him hEn hB hΨ he₂
  rw [abs_of_pos (by positivity : (0 : ℝ) < (r ^ 2)⁻¹)] at k
  have hs : ((r : ℂ) ^ 2)⁻¹ = ((((r ^ 2)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
  rw [hs, ← hmult]
  exact k

end QD.Rowslattice
