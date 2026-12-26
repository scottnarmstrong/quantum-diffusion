module

public import QD.Proofs.PCut.Cut
public import QD.Statements.M2.M2Inverses
public import UnboundedSpectral.Defs.Calculus
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import QD.Lib.BlockDecay
public import QD.Lib.SchurComplement
public import QD.Lib.SupDist

/-!
# Proposition 15.1: the cube matrix, the resolvent read by the calculus, and (15.1) on the event of the block bounds

Paper §15 (the site variances of the cube: the factor at most `√2`), proof of Proposition 15.1 (the blocks of
`H^Λ_1`) (Step 3: the finite resolvent decays by Lemma 6.14).
-/

@[expose] public section

open UnboundedSpectral QD.Lib.CubeLaw
open scoped Matrix NNReal ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace QD.PCut

open QD.Lib.CubeEntries QD.Lib.LatticeSelfAdjoint

variable {Ω : Type*} {M : ℕ} {cf : Cond} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) {Λ : Finset Site}
  (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)

include hc hdeg in
lemma factor_le (x y : Λ) : 0 ≤ factor cf Λ x y ∧ factor cf Λ x y ≤ √2 := by
  unfold factor
  split_ifs
  · refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
    have h1 : walkMatrix cf Λ x x ≤ 1 := by
      unfold walkMatrix
      rw [ite_eq_left rfl]
      have : 0 ≤ ∑ y' ∈ Λ.erase x.1, cf.bond x.1 y' := Finset.sum_nonneg fun y _ => QD.Lib.Walk.bond_nonneg hc _ _
      linarith
    have h2 : 1 / 2 ≤ walk cf x.1 x.1 := by
      unfold walk
      rw [ite_eq_left rfl]
      linarith [hdeg x.1]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · exact ⟨zero_le_one, Real.one_le_sqrt.2 one_le_two⟩

include hc hdeg in
/-- The blocks of `H^Λ_1` are at most `√2` times those of `H`. -/
lemma norm_cube_block_le (x y : Λ) :
    matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω) x y) ≤
      √2 * matOpNorm (Matrix.of fun o o' => latticeBM cf W 1 ω (x.1, o) (y.1, o')) := by
  have h : block (hermitianBM (walkMatrix cf Λ) W 1 ω) x y =
      (factor cf Λ x y : ℂ) • Matrix.of fun o o' => latticeBM cf W 1 ω (x.1, o) (y.1, o') := by
    ext o o'
    exact cube_apply W ω hc hdeg (x, o) (y, o')
  have h1 := factor_le hc hdeg x y
  unfold matOpNorm
  rw [h, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1.1]
  exact mul_le_mul_of_nonneg_right h1.2 (norm_nonneg _)

/-- The calculus of a self-adjoint operator at `s ↦ (s - z)⁻¹` is its resolvent. -/
lemma calculus_eq_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus A Φ) {z : ℂ} (hz : z.im ≠ 0)
    {R : E →L[ℂ] E} (hR : IsResolvent A z R) : Φ (fun s => ((s : ℂ) - z)⁻¹) = R := by
  have h : ∀ ψ : E, ⟪ψ, Φ (fun s => ((s : ℂ) - z)⁻¹) ψ⟫_ℂ = ⟪ψ, R ψ⟫_ℂ := by
    intro ψ
    obtain ⟨μ, hμ, hf⟩ := hΦ.2 ψ
    obtain ⟨hmem, he⟩ := hR.1 ψ
    have hbd : ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := fun s => by
      rw [norm_inv]
      refine inv_anti₀ (abs_pos.2 hz) ?_
      have := Complex.abs_im_le_norm ((s : ℂ) - z)
      rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
    rw [hf _ (by fun_prop) ⟨_, hbd⟩]
    exact hμ.2 z hz ⟨R ψ, hmem⟩ he
  have h' : (Φ (fun s => ((s : ℂ) - z)⁻¹) : E →ₗ[ℂ] E) = (R : E →ₗ[ℂ] E) := by
    refine (ext_inner_map _ _).1 fun ψ => ?_
    rw [← inner_conj_symm, ← inner_conj_symm ((R : E →ₗ[ℂ] E) ψ)]
    exact congrArg conj (h ψ)
  exact ContinuousLinearMap.coe_injective h'

omit hc hdeg in
/-- **(15.1) for both resolvents**, on the event that the blocks meeting `Λ` are bounded. -/
lemma cut_clause (hinv : QD.M2Inverses.Stmt) (hres : UnboundedSpectral.SelfAdjointResolvent.Stmt) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (M : ℕ) (Ω : Type) (cf : Cond), (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) (n : ℕ) (Λ : Finset Site), IsCubeOfSide Λ n →
      ∀ b : ℝ, 1 ≤ b →
      (∀ x y : Site, y ∈ Λ → matOpNorm (Matrix.of fun o o' => latticeBM cf W 1 ω (x, o) (y, o')) ≤ b) →
      (∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω) x y) ≤ b) →
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
      ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
        let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          (hermitianBM (walkMatrix cf Λ) W 1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
        let bound : ℝ := 108 * Real.exp c0 * (n : ℝ) ^ 3 * b * η ^ (-2 : ℤ) * Real.exp (-(c0 / 2 * R * η / b)) * ‖ψ‖
        ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 *ᵥ restrictToCube Λ ψ)‖ ≤ bound ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - z)⁻¹)) ψ -
            extendCubeVec (G1ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ bound := by
  obtain ⟨c0, hc0, hdec⟩ := hinv.1
  refine ⟨c0, hc0, ?_⟩
  intro M Ω cf hc hdeg W ω n Λ hΛ b hb hbH hbH1 Φ hΦ E η R hη hη1 hR ψ hψ z G1 bound
  set H := latticeBM cf W 1 ω with hH
  set H1 := hermitianBM (walkMatrix cf Λ) W 1 ω with hH1
  set Z := H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hZ
  have hzim : z.im = η := by simp [z]
  have hz0 : z.im ≠ 0 := by rw [hzim]; exact hη.ne'
  have hHerm : H1.IsHermitian := by
    rw [hH1, hermitianBM_eq_gauss W 1 ω (walkMatrix cf Λ) QD.Lib.Walk.walkMatrix_symm
      (fun x y h h' => walk_far cf hc hdeg h h')]
    refine QD.Lib.GaussMatrix.gauss_isHermitian (fun p q => ?_) _
    rw [QD.Lib.Walk.walkMatrix_symm]
  have hU : IsUnit Z := QD.Lib.SchurComplement.isUnit_sub_smul hHerm (by rw [hzim]; exact hη)
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).1 hU
  have hoff : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → H1 p q = H (p.1.1, p.2) (q.1.1, q.2) := fun p q h => by
    rw [hH1, cube_apply W ω hc hdeg, factor, ite_eq_right h, Complex.ofReal_one, one_mul]
  have hin : ∀ p q : Λ × Fin M, p.1 = q.1 → p.1 ∉ edge Λ → H1 p q = H (p.1.1, p.2) (q.1.1, q.2) := by
    intro p q h hx
    have h1 : 0 < walk cf p.1.1 p.1.1 := by
      unfold walk
      rw [ite_eq_left rfl]
      linarith [hdeg p.1.1]
    rw [hH1, cube_apply W ω hc hdeg, factor, ite_eq_left h, walkMatrix_diag_eq p.1 hx, div_self h1.ne',
      Real.sqrt_one, Complex.ofReal_one, one_mul]
  have h0 : ∀ a a' : Site × Fin M, a'.1 ∉ near a.1 → H a a' = 0 := fun a a' h =>
    latticeBM_eq_zero_of_far cf W 1 ω h
  have hrange : OrbHasRange 1 Z := by
    intro x y h
    have hxy : x ≠ y := fun e => by
      rw [e, QD.Lib.Walk.supDist_self] at h
      norm_num at h
    have hfar : y.1 ∉ near x.1 := fun hn => by
      have h1 : supDist x.1 y.1 ≤ 1 := Finset.sup_le fun i _ => by
        have := mem_near.1 hn i
        omega
      exact absurd h (not_lt.2 (by exact_mod_cast h1))
    ext o o'
    have h2 : ((x, o) : Λ × Fin M) ≠ (y, o') := fun e => hxy (congrArg Prod.fst e)
    simp only [block, hZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h2, smul_zero, sub_zero,
      Matrix.zero_apply]
    rw [hoff _ _ hxy]
    exact h0 _ _ hfar
  have hZoff : ∀ x y : Λ, x ≠ y → matOpNorm (block Z x y) ≤ b := by
    intro x y hxy
    have h1 : block Z x y = block H1 x y := by
      ext o o'
      have h2 : ((x, o) : Λ × Fin M) ≠ (y, o') := fun e => hxy (congrArg Prod.fst e)
      simp only [block, hZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h2, smul_zero, sub_zero]
    rw [h1]
    exact hbH1 x y
  have hZinv : matOpNorm Z⁻¹ ≤ η⁻¹ := by
    refine QD.Lib.BlockDecay.norm_inv_le_of_neg_im Z hU hη fun v => le_of_eq ?_
    have h1 : (star v ⬝ᵥ (H1 *ᵥ v)).im = 0 := hHerm.im_star_dotProduct_mulVec_self v
    have h2 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hZ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_im, h1, h2, smul_eq_mul, Complex.im_mul_ofReal, hzim]
    ring
  have hb0 : (0 : ℝ) ≤ b := by linarith
  set K := 2 * η⁻¹ * (Real.exp c0 * Real.exp (-(c0 / 2 * R * η / b))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hdecay : ∀ x y : Λ, x ∈ edge Λ → (∀ y' : Site, y' ∉ Λ → R ≤ (supDist y.1 y' : ℝ)) →
      matOpNorm (block Z⁻¹ x y) ≤ K ∧ matOpNorm (block Z⁻¹ y x) ≤ K := by
    intro x y hx hy
    obtain ⟨x', hx', hx'Λ⟩ := (Finset.mem_filter.1 hx).2
    have hd : R - 1 ≤ (supDist x.1 y.1 : ℝ) := by
      have h1 := hy x' hx'Λ
      have h2 : supDist y.1 x' ≤ supDist x.1 y.1 + 1 := by
        refine (QD.Lib.Walk.supDist_triangle y.1 x.1 x').trans ?_
        rw [QD.Lib.SupDist.supDist_comm y.1]
        refine Nat.add_le_add_left (Finset.sup_le fun i _ => ?_) _
        have := mem_near.1 hx' i
        omega
      have h3 : (supDist y.1 x' : ℝ) ≤ supDist x.1 y.1 + 1 := by exact_mod_cast h2
      linarith
    have key : ∀ x y : Λ, R - 1 ≤ (supDist x.1 y.1 : ℝ) → matOpNorm (block Z⁻¹ x y) ≤ K := by
      intro x y hd
      refine (hdec Λ M Z b η⁻¹ hU hrange hb0 hZoff hZinv x y).trans ?_
      rw [hK, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hden : 0 < 1 + b * η⁻¹ := by positivity
      rw [div_le_iff₀ hden]
      have h1 : (1 + b * η⁻¹) * (R * η / b) ≤ 2 * R := by
        have h2 : (1 + b * η⁻¹) * (R * η / b) = R * (η / b) + R := by
          have hb' : b ≠ 0 := by linarith
          have hη' := hη.ne'
          field_simp
        have h3 : η / b ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have h4 := mul_le_mul_of_nonneg_left h3 hR
        linarith
      have h3 : 1 ≤ 1 + b * η⁻¹ := le_add_of_nonneg_right (mul_nonneg hb0 (inv_nonneg.2 hη.le))
      have h4 : c0 / 2 * R * η / b = c0 / 2 * (R * η / b) := by ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h1 (half_pos hc0).le
      have h6 := mul_le_mul_of_nonneg_left h3 hc0.le
      have h7 := mul_le_mul_of_nonneg_left hd hc0.le
      nlinarith
    refine ⟨key x y hd, key y x ?_⟩
    rwa [QD.Lib.SupDist.supDist_comm]
  obtain ⟨-, ⟨G, hG⟩, hprops⟩ := (hres (Hil M) (hamOp H).closure).2 hΦ.1
  have hT : ∀ w : ℂ, w.im ≠ 0 → ∀ v : (hamOp H).domain, G w (hamOp H v - w • (v : Hil M)) = v := by
    intro w hw v
    have hle := LinearPMap.le_closure (hamOp H)
    have h1 := (hG w hw).2 ⟨(v : Hil M), hle.1 v.2⟩
    rwa [← hle.2 (x := v) (y := ⟨(v : Hil M), hle.1 v.2⟩) rfl] at h1
  have hwim : (conj z).im ≠ 0 := by
    rw [Complex.conj_im]
    exact neg_ne_zero.2 hz0
  have hn1 : ‖G z‖ ≤ η⁻¹ := by
    have := (hprops G hG z hz0).1
    rwa [hzim, abs_of_pos hη] at this
  have hn2 : ‖G (conj z)‖ ≤ η⁻¹ := by
    have := (hprops G hG (conj z) hwim).1
    rwa [Complex.conj_im, abs_neg, hzim, abs_of_pos hη] at this
  have hΦz : Φ (fun s => ((s : ℂ) - z)⁻¹) = G z := calculus_eq_resolvent hΦ hz0 (hG z hz0)
  have hfin : ∀ T : ℝ, T ≤ η⁻¹ → T * (54 * b * (K * (n : ℝ) ^ 3 * ‖ψ‖)) ≤ bound := by
    intro T hT'
    refine (mul_le_mul_of_nonneg_right hT' (by positivity)).trans (le_of_eq ?_)
    have h2 : η ^ (-2 : ℤ) = η⁻¹ * η⁻¹ := by
      rw [zpow_neg, ← mul_inv, zpow_two]
    simp only [bound, hK, h2]
    ring
  have hRm : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hdet
  have hRm' : (H1 - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * (Z⁻¹)ᴴ = 1 := by
    have h1 : Zᴴ = H1 - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      rw [hZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHerm.eq]
      rfl
    rw [← h1, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul Z hdet, Matrix.conjTranspose_one]
  have hK' : ∀ x y : Λ, x ∈ edge Λ → (∀ y' : Site, y' ∉ Λ → R ≤ (supDist y.1 y' : ℝ)) →
      matOpNorm (block (Z⁻¹)ᴴ x y) ≤ K := by
    intro x y hx hy
    have h1 : block (Z⁻¹)ᴴ x y = (block Z⁻¹ y x)ᴴ := rfl
    have h2 : matOpNorm (block Z⁻¹ y x)ᴴ = matOpNorm (block Z⁻¹ y x) := by
      unfold matOpNorm
      rw [← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def, Matrix.l2_opNorm_conjTranspose]
    rw [h1, h2]
    exact (hdecay x y hx hy).2
  constructor
  · rw [hΦz]
    exact (cut_estimate hΛ H h0 H1 Z⁻¹ z hRm (G z) (hT z hz0) hoff hin hb0 hbH hbH1 ψ hK0 hψ
      fun x y hx hy => (hdecay x y hx hy).1).trans (hfin _ hn1)
  · rw [hΦz, (hprops G hG z hz0).2.1]
    exact (cut_estimate hΛ H h0 H1 (Z⁻¹)ᴴ (conj z) hRm' (G (conj z)) (hT _ hwim) hoff hin hb0 hbH hbH1 ψ hK0 hψ
      hK').trans (hfin _ hn2)

end QD.PCut
