module

public import QD.Defs.M10.Coupling
public import QD.Defs.Model.Semicircle
public import QD.Lib.BlockDecay
public import QD.Lib.BlockNorm
public import QD.Lib.CrudeMono
public import QD.Lib.MatImPart
public import QD.Lib.Resolvent

/-!
# Lemma 15.5: the deterministic linear algebra

The blocks of the infinite resolvent from the cut bound (15.1), the resolvent identity of the
finite cube, and the imaginary parts and traces under a perturbation in norm.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M10Strip

variable {M : ℕ} {Λ : Finset Site}

/-- The norm of a block of an operator is at most `β` if the operator moves vectors of that column by at most `β` times their
norm, up to a finite matrix extended by zero. -/
lemma cut_block (A : Hil M →L[ℂ] Hil M) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x' : Site} (hx : x' ∈ Λ) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x') →
      ‖A ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖)
    (y : Site) :
    ‖siteBlock M A y x' - (if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0)‖ ≤ β := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hβ fun v => ?_
  set ψ : Hil M := ∑ o : Fin M, v o • basisVec x' o with hψ
  have hψap : ∀ p : Site × Fin M, ψ p = if p.1 = x' then v p.2 else 0 := by
    intro p
    obtain ⟨z, a⟩ := p
    rw [hψ, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
    by_cases hz : z = x'
    · subst hz
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · simp
      · intro o _ ho
        rw [Pi.single_eq_of_ne (by simp [Ne.symm ho]), mul_zero]
      · simp
    · rw [ite_eq_right hz]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [Pi.single_eq_of_ne (by simp [hz]), mul_zero]
  have hsum : ∀ (s : Finset (Site × Fin M)) (f : Hil M), ∑ p ∈ s, ‖f p‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro s f
    have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
    simpa using this
  have hψn : ‖ψ‖ = ‖v‖ := by
    have h1 : ‖ψ‖ ≤ ‖v‖ := by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) fun s => ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ p ∈ s, ‖ψ p‖ ^ 2 ≤ ∑ p ∈ ({x'} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M)), ‖ψ p‖ ^ 2 := by
        rw [← Finset.sum_filter_of_ne (s := s) (p := fun p => p.1 = x')]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_product, Finset.mem_singleton]
          exact ⟨hp.2, Finset.mem_univ _⟩
        · intro p _ hp
          by_contra hne
          rw [hψap, ite_eq_right hne] at hp
          simp at hp
      refine hle.trans_eq ?_
      rw [Finset.sum_product, Finset.sum_singleton]
      exact Finset.sum_congr rfl fun o _ => by rw [hψap, ite_eq_left rfl]
    have h2 : ‖v‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      have := hsum (({x'} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M))) ψ
      rw [Finset.sum_product, Finset.sum_singleton] at this
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl fun o _ => by rw [hψap, ite_eq_left rfl]
    exact le_antisymm h1 ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)
  have hmain := h ψ fun p hp => by
    by_contra hne
    exact hp (by rw [hψap, ite_eq_right hne])
  set d : Hil M := A ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ) with hd
  set B := siteBlock M A y x' - (if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0) with hB
  have hAψ : ∀ o : Fin M, (A ψ) (y, o) = (siteBlock M A y x' *ᵥ fun o' => v o') o := by
    intro o
    have e : ∀ f : Hil M, f (y, o) = inner ℂ (basisVec y o) f := by
      intro f
      rw [basisVec, lp.inner_single_left]
      simp
    rw [e, hψ, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  have hrestr : ∀ q : Λ × Fin M, restrictToCube Λ ψ q = if q.1 = ⟨x', hx⟩ then v q.2 else 0 := by
    intro q
    rw [restrictToCube, hψap]
    simp only [Subtype.ext_iff]
  have hext : ∀ o : Fin M, (extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ) : Hil M) (y, o) =
      ((if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0) *ᵥ fun o' => v o') o := by
    intro o
    have happ : ∀ w : Λ × Fin M → ℂ, (extendCubeVec w : Hil M) (y, o) =
        ∑ p : Λ × Fin M, if p.1.1 = y ∧ p.2 = o then w p else 0 := by
      intro w
      rw [extendCubeVec, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
      by_cases hp : p.1.1 = y ∧ p.2 = o
      · rw [ite_eq_left hp, hp.1, hp.2, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right hp, Pi.single_eq_of_ne, mul_zero]
        rw [Ne, Prod.mk.injEq]
        exact fun hc => hp ⟨hc.1.symm, hc.2.symm⟩
    rw [happ]
    by_cases hy : y ∈ Λ
    · rw [dite_eq_left hy, Finset.sum_eq_single (⟨y, hy⟩, o)]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
        change ∑ q : Λ × Fin M, G₁ (⟨y, hy⟩, o) q * restrictToCube Λ ψ q = ∑ o', block G₁ ⟨y, hy⟩ ⟨x', hx⟩ o o' * v o'
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨x', hx⟩ : Λ)]
        · exact Finset.sum_congr rfl fun o' _ => by rw [hrestr, ite_eq_left rfl]; rfl
        · intro z _ hz
          exact Finset.sum_eq_zero fun o' _ => by rw [hrestr, ite_eq_right hz, mul_zero]
        · simp
      · intro p _ hp
        rw [ite_eq_right]
        exact fun hc => hp (Prod.ext (Subtype.ext hc.1) hc.2)
      · simp
    · rw [dite_eq_right hy, Matrix.zero_mulVec, Pi.zero_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right]
      exact fun hc => hy (hc.1 ▸ p.1.2)
  have hcomp : ∀ o : Fin M, (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) o = d (y, o) := by
    intro o
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) o = (B *ᵥ fun o' => v o') o := rfl
    rw [h1, hB, Matrix.sub_mulVec, Pi.sub_apply, hd, lp.coeFn_sub, Pi.sub_apply, hAψ, hext]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ ‖d‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    have := hsum (({y} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M))) d
    rw [Finset.sum_product, Finset.sum_singleton] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun o _ => by rw [hcomp]
  rw [← hψn]
  exact hle.trans hmain

/-- The blocks of the adjoint operator. -/
lemma siteBlock_adjoint (A : Hil M →L[ℂ] Hil M) (x y : Site) :
    siteBlock M (ContinuousLinearMap.adjoint A) x y = (siteBlock M A y x)ᴴ := by
  ext o o'
  change inner ℂ (basisVec x o) (ContinuousLinearMap.adjoint A (basisVec y o')) =
    star (inner ℂ (basisVec y o') (A (basisVec x o)))
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent of a Hermitian matrix at `z`, `Im z > 0`: it is a two-sided inverse with norm at most `(Im z)⁻¹`. -/
lemma resolvent_facts {H : Matrix (n × Fin M) (n × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • 1) ∧ ‖(H - z • (1 : Matrix (n × Fin M) (n × Fin M) ℂ))⁻¹‖ ≤ z.im⁻¹ := by
  have harg : shiftedArg H (0 : Matrix n n ℝ) 1 z 0 = H - z • 1 := by
    rw [shiftedArg]
    simp
  have hu : IsUnit (H - z • (1 : Matrix (n × Fin M) (n × Fin M) ℂ)) := by
    rw [← harg]
    exact QD.Lib.Resolvent.isUnit_arg hH 1 z 0 fun x => by simpa using hz
  refine ⟨hu, QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ hu hz fun v => le_of_eq ?_⟩
  have h1 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
    have := hH.im_star_dotProduct_mulVec_self v
    simpa using this
  have h2 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
    push_cast
    rfl
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_im,
    h1, h2, smul_eq_mul, Complex.im_mul_ofReal, zero_sub, neg_neg]

/-- The resolvent identity: the Lipschitz bound of the resolvent of a Hermitian matrix in the upper half-plane. -/
lemma resolvent_lipschitz {H : Matrix (n × Fin M) (n × Fin M) ℂ} (hH : H.IsHermitian) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) :
    ‖(H - z • (1 : Matrix (n × Fin M) (n × Fin M) ℂ))⁻¹ - (H - w • 1)⁻¹‖ ≤ ‖z - w‖ * z.im⁻¹ * w.im⁻¹ := by
  obtain ⟨huz, hnz⟩ := resolvent_facts hH hz
  obtain ⟨huw, hnw⟩ := resolvent_facts hH hw
  have hdz := (Matrix.isUnit_iff_isUnit_det _).1 huz
  have hdw := (Matrix.isUnit_iff_isUnit_det _).1 huw
  have e : (H - z • (1 : Matrix (n × Fin M) (n × Fin M) ℂ))⁻¹ - (H - w • 1)⁻¹ =
      (z - w) • ((H - z • 1)⁻¹ * (H - w • 1)⁻¹) := by
    have h1 : (H - z • (1 : Matrix (n × Fin M) (n × Fin M) ℂ))⁻¹ * ((H - w • 1) - (H - z • 1)) * (H - w • 1)⁻¹ =
        (H - z • 1)⁻¹ - (H - w • 1)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdw, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hdz, Matrix.one_mul]
    have h2 : (H - w • (1 : Matrix (n × Fin M) (n × Fin M) ℂ)) - (H - z • 1) = (z - w) • 1 := by
      rw [sub_smul]
      abel
    rw [← h1, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [e, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul hnz hnw (norm_nonneg _) (inv_nonneg.2 hz.le)

/-- The normalized trace is at most the norm. -/
lemma norm_normTrace_le (A : Matrix (Fin M) (Fin M) ℂ) : ‖(M : ℂ)⁻¹ * A.trace‖ ≤ ‖A‖ := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp [Matrix.trace]
  have hentry : ∀ i, ‖A i i‖ ≤ ‖A‖ := by
    intro i
    have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single i (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ h
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
    simp
  have hsum : ‖A.trace‖ ≤ M * ‖A‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hentry i).trans_eq ?_)
    simp
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hM']
  exact hsum

/-- A lower bound of the imaginary part persists under a perturbation in norm. -/
lemma posSemidef_imPart_perturb {A B : Matrix (Fin M) (Fin M) ℂ} {c c' e : ℝ} (he : 0 < e)
    (h : (matImPart A - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef) (hAB : ‖B - A‖ ≤ e)
    (hc : c' ≤ c - e) : (matImPart B - ((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hD : (matImPart (B - A)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul',
      star_sub, star_inv₀, Complex.star_def, Complex.conj_I, map_ofNat, Complex.conj_conj]
    ring
  have h2 := (QD.Lib.CrudeMono.posSemidef_of_norm_le hD he ((QD.Lib.MatImPart.norm_matImPart_le _).trans hAB)).2
  have h3 : ((((c - e) - c' : ℝ)) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hc)
  have hadd : matImPart B = matImPart A + matImPart (B - A) := by
    simp only [matImPart, Matrix.conjTranspose_sub, ← smul_add]
    congr 1
    abel
  have := (h.add h2).add h3
  convert this using 1
  rw [hadd]
  simp only [Complex.ofReal_sub, sub_smul]
  abel

/-- The point number `i` of the mesh of `[a, b]` with `N` intervals. -/
@[expose] noncomputable def meshPt (a b : ℝ) (N i : ℕ) : ℝ :=
  a + i * ((b - a) / N)

lemma meshPt_zero (a b : ℝ) (N : ℕ) : meshPt a b N 0 = a := by
  simp [meshPt]

lemma meshPt_last (a b : ℝ) {N : ℕ} (hN : 0 < N) : meshPt a b N N = b := by
  have : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  rw [meshPt, mul_div_cancel₀ _ this, add_sub_cancel]

lemma meshPt_mem {a b : ℝ} (hab : a ≤ b) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : meshPt a b N i ∈ Set.Icc a b := by
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg _)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh), ?_⟩
  refine le_trans ?_ (meshPt_last a b hN).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hh)

/-- Every point of `[a, b]` is within one spacing of a mesh point. -/
lemma exists_meshPt_near {a b x : ℝ} (hx : x ∈ Set.Icc a b) {N : ℕ} (hN : 0 < N) :
    ∃ i ≤ N, |x - meshPt a b N i| ≤ (b - a) / N := by
  have hab : a ≤ b := hx.1.trans hx.2
  rcases hab.eq_or_lt with h | h
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hxa : x = a := le_antisymm (h ▸ hx.2) hx.1
    rw [meshPt_zero, hxa, ← h]
    simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < (b - a) / N := div_pos (sub_pos.2 h) hN'
  have hq : 0 ≤ (x - a) / ((b - a) / N) := div_nonneg (sub_nonneg.2 hx.1) hs.le
  refine ⟨⌊(x - a) / ((b - a) / N)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hs, mul_div_cancel₀ _ hN'.ne']
    exact sub_le_sub_right hx.2 _
  have h1 := (le_div_iff₀ hs).1 (Nat.floor_le hq)
  have h2 := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((x - a) / ((b - a) / N)))
  rw [meshPt, abs_le]
  constructor <;> linarith only [h1, h2, hs]

end QD.M10Strip
