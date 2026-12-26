module

public import QD.Defs.M10.Strip
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import UnboundedSpectral.Defs.Calculus
public import QD.Lib.CutBlock
public import QD.Lib.CrudeMono
public import QD.Lib.ImaginaryTools
public import QD.Lib.LatticeSupport
public import Mathlib.Topology.Bases

/-!
# Library: the diagonal block of the resolvent at positive height

proof of Proposition 15.3: a Borel calculus gives the resolvent; the norm of the diagonal block is at most `η⁻¹`; the
Ward identity and Cauchy–Schwarz give the lower bound of its imaginary part in terms of the blocks of `H` about the site. Also
the continuity of `‖G_xx‖ + ‖(Im G_xx)⁻¹‖` and suprema over dense subsets.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder InnerProductSpace ENNReal

namespace QD.Lib.DiagonalResolvent

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The calculus at `s ↦ (s - z)⁻¹` is the resolvent, with the norm bound, the resolvent identity and the Ward identity. -/
lemma calculus_resolvent (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) {z : ℂ}
    (hz : z.im ≠ 0) :
    let R : ℂ → Hil M →L[ℂ] Hil M := fun z => Φ fun s => ((s : ℂ) - z)⁻¹
    IsResolvent A z (R z) ∧ ‖R z‖ ≤ |z.im|⁻¹ ∧ (∀ w : ℂ, w.im ≠ 0 → R z - R w = (z - w) • (R z * R w)) ∧
      ∀ ψ : Hil M, (⟪ψ, R z ψ⟫_ℂ).im = z.im * ‖R z ψ‖ ^ 2 := by
  intro R
  obtain ⟨-, h⟩ := hSA (Hil M) A
  obtain ⟨-, ⟨G, hG⟩, hGz⟩ := h hΦ.1
  have heq : ∀ z : ℂ, z.im ≠ 0 → R z = G z := by
    intro z hz
    have hform : ∀ ψ : Hil M, ⟪ψ, R z ψ⟫_ℂ = ⟪ψ, G z ψ⟫_ℂ := by
      intro ψ
      obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
      have hm : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ := (Complex.measurable_ofReal.sub_const _).inv
      have hb : ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
        intro s
        rw [norm_inv]
        refine inv_anti₀ (abs_pos.2 hz) (le_trans ?_ (Complex.abs_im_le_norm _))
        simp
      obtain ⟨hmem, happ⟩ := (hG z hz).1 ψ
      rw [hint _ hm ⟨_, hb⟩]
      exact hμ.2 z hz ⟨G z ψ, hmem⟩ happ
    have hlin : (R z : Hil M →ₗ[ℂ] Hil M) = (G z : Hil M →ₗ[ℂ] Hil M) := by
      refine (ext_inner_map _ _).1 fun ψ => ?_
      rw [← inner_conj_symm, ← inner_conj_symm ((G z : Hil M →ₗ[ℂ] Hil M) ψ)]
      exact congrArg _ (hform ψ)
    exact ContinuousLinearMap.coe_injective hlin
  obtain ⟨hn, -, hid, hw⟩ := hGz G hG z hz
  refine ⟨heq z hz ▸ hG z hz, heq z hz ▸ hn, fun w hw' => ?_, fun ψ => heq z hz ▸ hw ψ⟩
  rw [heq z hz, heq w hw']
  exact hid w hw'

/-- A diagonal block has norm at most the norm of the operator. -/
lemma norm_siteBlock_le (T : Hil M →L[ℂ] Hil M) (x : Site) : ‖siteBlock M T x x‖ ≤ ‖T‖ := by
  have hx : x ∈ ({x} : Finset Site) := Finset.mem_singleton_self x
  have h := QD.Lib.CutBlock.cut_block T (0 : Matrix (({x} : Finset Site) × Fin M) (({x} : Finset Site) × Fin M) ℂ) hx
    (norm_nonneg T) (fun ψ _ => by
      have h0 : (extendCubeVec ((0 : Matrix (({x} : Finset Site) × Fin M) (({x} : Finset Site) × Fin M) ℂ) *ᵥ
          restrictToCube {x} ψ) : Hil M) = 0 := by
        rw [Matrix.zero_mulVec]
        simp [extendCubeVec]
      rw [h0, sub_zero]
      exact T.le_opNorm ψ) x
  rw [dite_eq_left hx] at h
  have h0 : block (0 : Matrix (({x} : Finset Site) × Fin M) (({x} : Finset Site) × Fin M) ℂ) ⟨x, hx⟩ ⟨x, hx⟩ = 0 := by
    ext o o'
    rfl
  rwa [h0, sub_zero] at h

lemma siteBlock_sub (T T' : Hil M →L[ℂ] Hil M) (x y : Site) :
    siteBlock M (T - T') x y = siteBlock M T x y - siteBlock M T' x y := by
  ext o o'
  change ⟪basisVec x o, (T - T') (basisVec y o')⟫_ℂ = _
  rw [sub_apply, inner_sub_right]
  rfl

/-- The norm of a diagonal block of the resolvent at positive height. -/
lemma norm_block_resolvent_le (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) {z : ℂ}
    (hz : 0 < z.im) (x : Site) : ‖latticeResolventBlock Φ z x x‖ ≤ z.im⁻¹ := by
  have h := (calculus_resolvent hSA hΦ hz.ne').2.1
  rw [abs_of_pos hz] at h
  exact (norm_siteBlock_le _ x).trans h

/-- The diagonal block of the resolvent is continuous on the upper half-plane. -/
lemma continuousOn_block (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) (x : Site) :
    ContinuousOn (fun z => latticeResolventBlock Φ z x x) {z : ℂ | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have hb : ∀ᶠ w in nhds z, ‖latticeResolventBlock Φ w x x - latticeResolventBlock Φ z x x‖ ≤
      ‖w - z‖ * (w.im⁻¹ * z.im⁻¹) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    change 0 < w.im at hw
    obtain ⟨-, hnw, hid, -⟩ := calculus_resolvent hSA hΦ hw.ne'
    obtain ⟨-, hnz, -, -⟩ := calculus_resolvent hSA hΦ hz.ne'
    rw [abs_of_pos hw] at hnw
    rw [abs_of_pos hz] at hnz
    unfold latticeResolventBlock
    rw [← siteBlock_sub, hid z hz.ne']
    refine (norm_siteBlock_le _ x).trans ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul hnw hnz (norm_nonneg _) (inv_nonneg.2 hw.le))) (norm_nonneg _)
  have h0 : Filter.Tendsto (fun w : ℂ => ‖w - z‖ * (w.im⁻¹ * z.im⁻¹)) (nhds z) (nhds 0) := by
    have h1 : Filter.Tendsto (fun w : ℂ => ‖w - z‖) (nhds z) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 Filter.tendsto_id
    have h2 : Filter.Tendsto (fun w : ℂ => w.im⁻¹ * z.im⁻¹) (nhds z) (nhds (z.im⁻¹ * z.im⁻¹)) :=
      ((Complex.continuous_im.tendsto z).inv₀ hz.ne').mul_const _
    simpa only [zero_mul] using h1.mul h2
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hb h0

/-- The vector with the amplitudes `v` on the orbitals of the site `x`. -/
noncomputable def vecAt (x : Site) (v : Fin M → ℂ) : Hil M :=
  ∑ o, v o • basisVec x o

lemma inner_basisVec_vecAt (x : Site) (v : Fin M → ℂ) (o : Fin M) : ⟪basisVec x o, vecAt x v⟫_ℂ = v o := by
  have h : ∀ o' : Fin M, ⟪basisVec x o, basisVec x o'⟫_ℂ = if o = o' then 1 else 0 := by
    intro o'
    rw [basisVec, basisVec, lp.inner_single_left]
    by_cases h : o = o'
    · subst h
      simp
    · simp [h]
  rw [vecAt, inner_sum]
  simp only [inner_smul_right, h, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ _)

lemma inner_vecAt_left (x : Site) (v : Fin M → ℂ) (f : Hil M) :
    ⟪vecAt x v, f⟫_ℂ = ∑ o, conj (v o) * ⟪basisVec x o, f⟫_ℂ := by
  rw [vecAt, sum_inner]
  simp only [inner_smul_left]

lemma norm_sq_vecAt (x : Site) (v : Fin M → ℂ) : ‖vecAt x v‖ ^ 2 = ∑ o, ‖v o‖ ^ 2 := by
  have h : ⟪vecAt x v, vecAt x v⟫_ℂ = ((∑ o, ‖v o‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_vecAt_left, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [inner_basisVec_vecAt, mul_comm, Complex.mul_conj']
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast at h ⊢; exact h)

lemma form_siteBlock (T : Hil M →L[ℂ] Hil M) (x : Site) (v : Fin M → ℂ) :
    star v ⬝ᵥ (siteBlock M T x x *ᵥ v) = ⟪vecAt x v, T (vecAt x v)⟫_ℂ := by
  rw [inner_vecAt_left]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : (siteBlock M T x x *ᵥ v) o = ⟪basisVec x o, T (vecAt x v)⟫_ℂ := by
    change ∑ o', siteBlock M T x x o o' * v o' = _
    conv_rhs => rw [vecAt, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  rw [h]
  rfl

/-- A lower bound of the imaginary parts of the forms bounds the imaginary part in the Loewner order. -/
lemma posSemidef_imPart_of_form (B : Matrix (Fin M) (Fin M) ℂ) (c : ℝ)
    (h : ∀ v : Fin M → ℂ, c * ∑ o, ‖v o‖ ^ 2 ≤ (star v ⬝ᵥ (B *ᵥ v)).im) :
    (matImPart B - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hH : (matImPart B - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian :=
    (QD.Lib.ImaginaryTools.isHermitian_matImPart B).sub
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal c))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have hvv : star v ⬝ᵥ v = ((∑ o, ‖v o‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have hstar : star v ⬝ᵥ (Bᴴ *ᵥ v) = conj (star v ⬝ᵥ (B *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    exact Matrix.star_dotProduct _ _
  have him : star v ⬝ᵥ (matImPart B *ᵥ v) = (((star v ⬝ᵥ (B *ᵥ v)).im : ℝ) : ℂ) := by
    rw [matImPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, hstar, Complex.sub_conj,
      smul_eq_mul]
    push_cast
    field_simp
  rw [Matrix.sub_mulVec, dotProduct_sub, him, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hvv,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.2 (h v)

/-- The block `(y, x)` of an infinite matrix. -/
def blockOf (H : Mat M) (y x : Site) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => H (y, o) (x, o')

/-- `H` applied to a vector at the site `x` whose columns live on the star of `x`. -/
lemma hamOp_vecAt (H : Mat M) (h0 : ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → H a b = 0)
    (x : Site) (v : Fin M → ℂ) : ∃ hψ : vecAt x v ∈ (hamOp H).domain,
      ‖hamOp H ⟨vecAt x v, hψ⟩‖ ^ 2 ≤
        (∑ y ∈ QD.Lib.LatticeSupport.starSites x, ‖blockOf H y x‖ ^ 2) * ‖vecAt x v‖ ^ 2 := by
  set N := QD.Lib.LatticeSupport.starSites x with hN
  have hb : ∀ o : Fin M, basisVec x o ∈ finSupp M := by
    intro o
    change (Function.support (basisVec x o : Site × Fin M → ℂ)).Finite
    refine (Set.finite_singleton ((x, o) : Site × Fin M)).subset fun a ha => ?_
    by_contra h
    refine ha ?_
    rw [basisVec, lp.single_apply, Pi.single_eq_of_ne (show a ≠ (x, o) from h)]
  set u : Fin M → finSupp M := fun o => ⟨basisVec x o, hb o⟩ with hu
  have hmem : vecAt x v ∈ finSupp M := Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (hb o)
  have hψu : (⟨vecAt x v, hmem⟩ : finSupp M) = ∑ o, v o • u o := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    rfl
  have hcol : ∀ o : Fin M, ∀ a : Site × Fin M, column H (x, o) a = H a (x, o) := by
    intro o a
    have hfin : (Function.support fun a => H a (x, o)).Finite := by
      refine (N ×ˢ (Finset.univ : Finset (Fin M))).finite_toSet.subset fun c hc => ?_
      by_contra h
      exact hc (h0 c (x, o) fun k => h (Finset.mem_product.2 ⟨k, Finset.mem_univ _⟩))
    have hm : Memℓp (fun a => H a (x, o)) 2 := (memℓp_zero hfin).of_exponent_ge zero_le
    unfold column
    rw [dite_eq_left hm]
  have hlin : ∀ o : Fin M, hamLin H (u o) = column H (x, o) := by
    intro o
    change (∑ᶠ b, (basisVec x o : Hil M) b • column H b) = _
    rw [finsum_eq_single _ (x, o)]
    · rw [basisVec, lp.single_apply, Pi.single_eq_same, one_smul]
    · intro b hb'
      rw [basisVec, lp.single_apply, Pi.single_eq_of_ne hb', zero_smul]
  have happ : hamOp H ⟨vecAt x v, hmem⟩ = ∑ o, v o • column H (x, o) := by
    change hamLin H ⟨vecAt x v, hmem⟩ = _
    rw [hψu, map_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [map_smul, hlin]
  have hco : ∀ a : Site × Fin M, (hamOp H ⟨vecAt x v, hmem⟩ : Hil M) a = (blockOf H a.1 x *ᵥ v) a.2 := by
    intro a
    rw [happ, lp.coeFn_sum, Finset.sum_apply]
    change _ = ∑ o, H (a.1, a.2) (x, o) * v o
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, hcol, smul_eq_mul, mul_comm]
  refine ⟨hmem, ?_⟩
  set f : Hil M := hamOp H ⟨vecAt x v, hmem⟩ with hf
  have hnorm : ‖f‖ ^ 2 = ∑ a ∈ N ×ˢ (Finset.univ : Finset (Fin M)), ‖f a‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]
    refine tsum_eq_sum fun a ha => ?_
    have haN : a.1 ∉ N := fun k => ha (Finset.mem_product.2 ⟨k, Finset.mem_univ _⟩)
    have : f a = 0 := by
      rw [hco]
      change ∑ o, H (a.1, a.2) (x, o) * v o = 0
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [h0 (a.1, a.2) (x, o) haN, zero_mul]
    rw [this, norm_zero]
    ring
  rw [hnorm, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 := Matrix.l2_opNorm_mulVec (blockOf H y x) (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  rw [norm_sq_vecAt]
  refine le_trans (le_of_eq ?_) h2
  exact Finset.sum_congr rfl fun o _ => by
    rw [hco]
    rfl

/-- **Cauchy–Schwarz for the resolvent** (proof of Proposition 15.3):
`⟪(A - z̄)ψ, (A - z)⁻¹ψ⟫ = ‖ψ‖²`. -/
lemma norm_le_of_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {z : ℂ} {ψ φ : E} (hψ : ψ ∈ A.domain) (hφ : φ ∈ A.domain)
    (happ : A ⟨φ, hφ⟩ - z • φ = ψ) {a r : ℝ} (ha : 0 ≤ a) (hr : ‖z‖ ≤ r) (hAψ : ‖A ⟨ψ, hψ⟩‖ ≤ a * ‖ψ‖) :
    ‖ψ‖ ≤ (a + r) * ‖φ‖ := by
  have hsym : ⟪A ⟨ψ, hψ⟩, φ⟫_ℂ = ⟪ψ, A ⟨φ, hφ⟩⟫_ℂ := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.1 hA] at h
    exact h ⟨ψ, hψ⟩ ⟨φ, hφ⟩
  have hkey : ⟪A ⟨ψ, hψ⟩ - conj z • ψ, φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_conj, hsym, eq_add_of_sub_eq happ, inner_add_right,
      inner_smul_right]
    ring
  have h1 : ‖ψ‖ ^ 2 ≤ ‖A ⟨ψ, hψ⟩ - conj z • ψ‖ * ‖φ‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (A ⟨ψ, hψ⟩ - conj z • ψ) φ
    rw [hkey, inner_self_eq_norm_sq_to_K, norm_pow] at h
    simpa using h
  have h3 : ‖A ⟨ψ, hψ⟩ - conj z • ψ‖ ≤ (a + r) * ‖ψ‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_conj, add_mul]
    exact add_le_add hAψ (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  rcases (norm_nonneg ψ).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (add_nonneg ha ((norm_nonneg _).trans hr)) (norm_nonneg _)
  refine le_of_mul_le_mul_left ?_ h
  calc ‖ψ‖ * ‖ψ‖ = ‖ψ‖ ^ 2 := by ring
    _ ≤ (a + r) * ‖ψ‖ * ‖φ‖ := h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    _ = ‖ψ‖ * ((a + r) * ‖φ‖) := by ring

/-- **Ward identity and Cauchy–Schwarz** (proof of Proposition 15.3): the lower bound of the imaginary part of the
diagonal block. -/
lemma posSemidef_block_lower (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (H : Mat M)
    (h0 : ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → H a b = 0)
    (hΦ : IsBorelCalculus (hamOp H).closure Φ) (x : Site) {z : ℂ} (hz : 0 < z.im) (hz3 : ‖z‖ ≤ 3) :
    (matImPart (latticeResolventBlock Φ z x x) -
      ((z.im / (18 * (1 + ∑ y ∈ QD.Lib.LatticeSupport.starSites x, ‖blockOf H y x‖ ^ 2)) : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  obtain ⟨S, hS⟩ : ∃ t : ℝ, t = ∑ y ∈ QD.Lib.LatticeSupport.starSites x, ‖blockOf H y x‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hS]
  refine posSemidef_imPart_of_form _ _ fun v => ?_
  obtain ⟨hψ, hbd⟩ := hamOp_vecAt H h0 x v
  rw [← hS] at hbd
  obtain ⟨hres, -, -, hward⟩ := calculus_resolvent hSA hΦ hz.ne'
  obtain ⟨hmem, happ⟩ := hres.1 (vecAt x v)
  have hψd : vecAt x v ∈ (hamOp H).closure.domain := (hamOp H).le_closure.1 hψ
  have hAψ : (hamOp H).closure ⟨vecAt x v, hψd⟩ = hamOp H ⟨vecAt x v, hψ⟩ := ((hamOp H).le_closure.2 rfl).symm
  have h2 : ‖hamOp H ⟨vecAt x v, hψ⟩‖ ≤ √S * ‖vecAt x v‖ := by
    have h := Real.sqrt_le_sqrt hbd
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hS0, Real.sqrt_sq (norm_nonneg _)] at h
  rw [← hAψ] at h2
  have hle := norm_le_of_resolvent hΦ.1 hψd hmem happ (Real.sqrt_nonneg S) hz3 h2
  have hw := hward (vecAt x v)
  change _ ≤ (star v ⬝ᵥ (siteBlock M (Φ fun s => ((s : ℂ) - z)⁻¹) x x *ᵥ v)).im
  rw [form_siteBlock, hw, ← norm_sq_vecAt x v]
  clear hw hAψ h2 happ hbd
  generalize ‖Φ (fun s => ((s : ℂ) - z)⁻¹) (vecAt x v)‖ = f at hle ⊢
  have hf : 0 ≤ (√S + 3) * f := (norm_nonneg _).trans hle
  have hsq : ‖vecAt x v‖ ^ 2 ≤ 18 * (1 + S) * f ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [Real.sq_sqrt hS0, sq_nonneg (√S - 3), hS0]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hS0])]
  calc z.im * ‖vecAt x v‖ ^ 2 ≤ z.im * (18 * (1 + S) * f ^ 2) := mul_le_mul_of_nonneg_left hsq hz.le
    _ = z.im * f ^ 2 * (18 * (1 + S)) := by ring

/-- A positive lower bound in the Loewner order gives positive definiteness. -/
lemma posDef_of_sub {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : (X - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) : X.PosDef := by
  have h1 : (((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hc)
  have h2 := h1.add_posSemidef h
  rwa [add_sub_cancel] at h2

/-- The supremum of a continuous function over a set equals the supremum over a dense subset. -/
lemma biSup_eq_of_dense {α : Type*} [TopologicalSpace α] {g : α → ℝ≥0∞} {s t : Set α} (hg : ContinuousOn g s)
    (hts : t ⊆ s) (hst : s ⊆ closure t) : ⨆ p ∈ s, g p = ⨆ p ∈ t, g p := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (biSup_mono hts)
  have h : g p ∈ closure (g '' t) := ((hg p hp).mono hts).mem_closure_image (hst hp)
  refine closure_minimal ?_ isClosed_Iic h
  rintro _ ⟨q, hq, rfl⟩
  exact le_biSup g hq

/-- `‖G_xx(E+iη)‖ + ‖(Im G_xx(E+iη))⁻¹‖` is continuous on the upper half-plane, where `Im G_xx ≻ 0`. -/
lemma continuousOn_size (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) (x : Site)
    {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, 0 < p.2)
    (hpos : ∀ p ∈ s, (matImPart (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x)).PosDef) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ENNReal.ofReal (matOpNorm (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x) +
        matOpNorm (matImPart (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x))⁻¹)) s := by
  have hz : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) s :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I).continuousOn
  have hG : ContinuousOn (fun p : ℝ × ℝ => latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x) s :=
    (continuousOn_block hSA hΦ x).comp hz fun p hp => by
      change 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im
      simpa using hs p hp
  have hIm : ContinuousOn (fun p : ℝ × ℝ =>
      matImPart (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x)) s := by
    have h : Continuous fun B : Matrix (Fin M) (Fin M) ℂ => matImPart B := by
      unfold matImPart
      fun_prop
    exact h.comp_continuousOn hG
  have hinv : ContinuousOn (fun p : ℝ × ℝ =>
      (matImPart (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x))⁻¹) s := by
    intro p hp
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (hpos p hp).isUnit
    have h : ContinuousAt Inv.inv
        (matImPart (latticeResolventBlock Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x)) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne_zero
    exact Filter.Tendsto.comp h (hIm p hp)
  exact ENNReal.continuous_ofReal.comp_continuousOn (hG.norm.add hinv.norm)

end QD.Lib.DiagonalResolvent
