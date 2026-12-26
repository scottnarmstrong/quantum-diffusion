module

public import QD.Proofs.M5Directions.Schur
public import QD.Proofs.M5Directions.Core

/-!
# Step 4: the least singular value of `P₊𝒲ₓ`

proof of Proposition 9.2. Condition on the matrix with `x` decoupled. On the count `λ_q((Im 𝒴^{(x)})_{𝒜ₓ𝒜ₓ}) ≥ t`,
let `V` be a frame of `q` leading eigenvectors. If `‖𝒲ₓ‖ ≤ L` blockwise and the form `Mₓ` of `u ↦ (𝒲ₓ u)^*(Im 𝒴^{(x)})𝒲ₓ u` has
a direction below `τ`, then `‖V^*𝒲ₓ w‖ ≤ √(τ/t) + √|𝒜ₓ| L δ` at a point `w` of a net of mesh `δ`; for fixed `w` the column `𝒲ₓ w`
is Gaussian with covariance `≥ c` on `𝒜ₓ`, and (9.29) bounds the probability.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M5Directions

open QD.Lib.ImaginaryTools QD.Lib.GaussMatrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

lemma continuous_matOpNorm {m : Type} [Fintype m] [DecidableEq m] :
    Continuous fun Z : Matrix m m ℂ => matOpNorm Z := by
  let f : Matrix m m ℂ →ₗ[ℂ] (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
    { toFun := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m)
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional f)

omit [Fintype σ] [DecidableEq σ] in
lemma continuous_decouple {ι : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    Continuous fun H : Matrix ι ι ℂ => decouple H I := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [decouple_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply b).comp (continuous_apply a)

lemma measurableSet_step4 (z : ℂ) (x : σ) (Nx : Finset σ) (q : ℕ) (t τ L : ℝ) :
    MeasurableSet {H : Matrix (σ × Fin M) (σ × Fin M) ℂ |
      q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H (orbitalsOf M {x})) z)) (orbitalsOf M Nx)) t ∧
        (∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) ∧ eigCountAtLeast (Mx H x z) τ < M} := by
  have hR : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ =>
      matResolvent (decouple H (orbitalsOf M {x})) z :=
    (measurable_resolvent z).comp (continuous_decouple _).measurable
  have hc : Continuous fun Y : Matrix (σ × Fin M) (σ × Fin M) ℂ => compress (matImPart Y) (orbitalsOf M Nx) := by
    unfold compress rectBlock matImPart
    fun_prop
  refine MeasurableSet.inter (measurableSet_le measurable_const (measurable_eigCountAtLeast (hc.measurable.comp hR)
    (fun H => (isHermitian_matImPart _).submatrix _) _)) (MeasurableSet.inter ?_ ?_)
  · have e : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | ∀ y ∈ Nx, matOpNorm (block H y x) ≤ L} =
        ⋂ y ∈ Nx, {H | matOpNorm (block H y x) ≤ L} := by
      ext H; simp
    have hm : MeasurableSet (⋂ y ∈ Nx, {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | matOpNorm (block H y x) ≤ L}) := by
      refine Finset.measurableSet_biInter _ fun y _ => measurableSet_le ?_ measurable_const
      have hb : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => block H y x := by unfold block; fun_prop
      exact (continuous_matOpNorm.comp hb).measurable
    rw [← e] at hm
    exact hm
  · have hW : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => WX H x := by
      refine continuous_pi fun c => continuous_pi fun o => ?_
      simp only [WX, Matrix.of_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply _).comp (continuous_apply c)
    have hI : Continuous fun Y : Matrix (σ × Fin M) (σ × Fin M) ℂ => matImPart Y := by unfold matImPart; fun_prop
    have hM : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => Mx H x z := by
      unfold Mx
      have h1 : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => (WX H x)ᴴ := (hW.matrix_conjTranspose).measurable
      exact ((Continuous.matrix_mul continuous_fst continuous_snd).measurable.comp
        (((Continuous.matrix_mul continuous_fst continuous_snd).measurable.comp
          (h1.prodMk (hI.measurable.comp hR))).prodMk hW.measurable))
    refine measurableSet_lt (measurable_eigCountAtLeast hM (fun H => ?_) τ) measurable_const
    unfold Mx
    exact Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_matImPart _)

/-- The decoupled matrix does not see the noise of the columns of `x`. -/
lemma decouple_joinNoise_site (sd : σ × Fin M → σ × Fin M → ℝ) (I : Finset (σ × Fin M))
    (f f' : {k // colPair (Iᶜ) I k} → ℝ) (y : {k // ¬ colPair (Iᶜ) I k} → ℝ) :
    decouple (gaussMatOfNoise sd (joinNoise _ f y)) I = decouple (gaussMatOfNoise sd (joinNoise _ f' y)) I := by
  ext a b
  simp only [decouple_apply]
  split_ifs with hab
  · rfl
  push Not at hab
  have h1 : ¬ colPair (Iᶜ) I (a, b) := by
    rintro (⟨-, hb⟩ | ⟨ha, -⟩)
    · exact hab.2 hb
    · exact hab.1 ha
  have h2 : ¬ colPair (Iᶜ) I (b, a) := by
    rintro (⟨-, hb⟩ | ⟨ha, -⟩)
    · exact hab.1 hb
    · exact hab.2 ha
  simp only [gaussMatOfNoise, joinNoise_apply, h1, h2, ↓reduceDIte]

omit [Fintype σ] [DecidableEq σ] in
lemma mem_site {x : σ} {c : σ × Fin M} : c ∈ orbitalsOf M ({x} : Finset σ) ↔ c.1 = x := by
  rw [orbitalsOf, Finset.mem_product, Finset.mem_singleton]
  simp

/-- The exposed columns of `x` applied to `w`. -/
lemma colLin_site (sd : σ × Fin M → σ × Fin M → ℝ) (x : σ) (w : Fin M → ℂ) (g : (σ × Fin M) × (σ × Fin M) → ℝ) :
    colLin sd (orbitalsOf M {x})ᶜ (orbitalsOf M {x}) (extSite x w) g = WX (gaussMatOfNoise sd g) x *ᵥ w := by
  funext c
  by_cases h : c.1 = x
  · have h1 : c ∉ (orbitalsOf M {x})ᶜ := by rw [Finset.mem_compl, not_not, mem_site]; exact h
    have h2 : c ∈ orbitalsOf M ({x} : Finset σ) := mem_site.2 h
    simp [colLin, WX, h, h2, Matrix.mulVec, dotProduct]
  · have h1 : c ∈ (orbitalsOf M {x})ᶜ := by rw [Finset.mem_compl, mem_site]; exact h
    simp only [colLin, LinearMap.coe_mk, AddHom.coe_mk, h1, ↓reduceIte]
    rw [Matrix.mulVec, dotProduct]
    simp only [WX, Matrix.of_apply, h, ↓reduceIte]
    rw [orbitalsOf, Finset.sum_product, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [extSite]

lemma nv_conj_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {W : Matrix m n ℂ} (hW : Wᴴ * W = 1)
    (v : m → ℂ) : QD.Lib.nv (Wᴴ *ᵥ v) ≤ QD.Lib.nv v := by
  set c := Wᴴ *ᵥ v
  have h1 : QD.Lib.nv c ^ 2 = (star v ⬝ᵥ (W *ᵥ c)).re := by
    rw [nv_sq, show star c = star v ᵥ* W from by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose],
      ← Matrix.dotProduct_mulVec]
  have h2 : QD.Lib.nv (W *ᵥ c) = QD.Lib.nv c := by
    rw [QD.Lib.nv, QD.Lib.nv, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nsq_toLp, nsq_toLp,
      nsq_mulVec_of_isometry hW]
  have h3 := (Complex.re_le_norm _).trans (norm_dot_le_nv v (W *ᵥ c))
  rw [← h1, h2] at h3
  have := norm_nonneg (WithLp.toLp 2 c)
  change 0 ≤ QD.Lib.nv c at this
  have := norm_nonneg (WithLp.toLp 2 v)
  change 0 ≤ QD.Lib.nv v at this
  nlinarith

lemma incl_supported {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (f : ι → ℂ) (hf : ∀ c ∉ A, f c = 0) :
    incl A *ᵥ ((incl A)ᴴ *ᵥ f) = f := by
  funext c
  simp only [Matrix.mulVec, dotProduct, incl, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    id]
  by_cases hc : c ∈ A
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro k _ hk
      have : c ≠ k.1 := fun e => hk (Subtype.ext e.symm)
      simp [this]
    · simp
  · rw [hf c hc]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : c ≠ k.1 := fun e => hc (e ▸ k.2)
    simp [this]

/-- The hopping from `x` on a vector, by the blocks at the neighbours. -/
lemma nv_WX_le (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (Nx : Finset σ) (hxN : x ∉ Nx)
    (hzero : ∀ c : σ × Fin M, c.1 ≠ x → c.1 ∉ Nx → ∀ o, H c (x, o) = 0) {L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) (v : Fin M → ℂ) :
    QD.Lib.nv (WX H x *ᵥ v) ≤ √(Nx.card) * L * QD.Lib.nv v := by
  have hsq : QD.Lib.nv (WX H x *ᵥ v) ^ 2 ≤ Nx.card * (L * QD.Lib.nv v) ^ 2 := by
    rw [QD.Lib.nv, nsq_toLp, nsq, Fintype.sum_prod_type]
    rw [← Finset.sum_subset (Finset.subset_univ Nx) fun y _ hy => Finset.sum_eq_zero fun o _ => by
      by_cases hyx : y = x
      · simp [WX, Matrix.mulVec, dotProduct, hyx]
      · simp [WX, Matrix.mulVec, dotProduct, hyx, hzero (y, o) hyx hy]]
    calc ∑ y ∈ Nx, ∑ o, ‖(WX H x *ᵥ v) (y, o)‖ ^ 2 ≤ ∑ _y ∈ Nx, (L * QD.Lib.nv v) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyx : y ≠ x := fun e => hxN (e ▸ hy)
          have e : ∑ o, ‖(WX H x *ᵥ v) (y, o)‖ ^ 2 = QD.Lib.nv (block H y x *ᵥ v) ^ 2 := by
            rw [← WX_site H hyx, QD.Lib.nv, nsq_toLp, nsq]
          rw [e]
          have h1 := (nv_mulVec_le (block H y x) v).trans
            (mul_le_mul_of_nonneg_right (hW y hy) (norm_nonneg (WithLp.toLp 2 v)))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Nx.card * (L * QD.Lib.nv v) ^ 2 := by simp
  have h0 : 0 ≤ √(Nx.card) * L * QD.Lib.nv v := by
    have := norm_nonneg (WithLp.toLp 2 v); positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero h0 (hsq.trans (le_of_eq ?_))
  rw [show (√(Nx.card : ℝ) * L * QD.Lib.nv v) ^ 2 = √(Nx.card : ℝ) ^ 2 * (L * QD.Lib.nv v) ^ 2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg _)]

omit [Fintype σ] [DecidableEq σ] in
lemma star_dot_mulVec' {n k : Type} [Fintype n] [Fintype k] (A : Matrix n n ℂ) (V : Matrix n k ℂ) (c : k → ℂ) :
    star (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c)) = star c ⬝ᵥ ((Vᴴ * A * V) *ᵥ c) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype σ] [DecidableEq σ] in
lemma nv_add_le {m : Type} [Fintype m] (f g : m → ℂ) : QD.Lib.nv (f + g) ≤ QD.Lib.nv f + QD.Lib.nv g := by
  unfold QD.Lib.nv
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma incl_mulVec_apply {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (g : A → ℂ) (k : A) :
    (incl A *ᵥ g) k.1 = g k := by
  simp only [Matrix.mulVec, dotProduct, incl, Matrix.submatrix_apply, Matrix.one_apply, id]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have : (k : ι) ≠ j := fun e => hj (Subtype.ext e).symm
    simp [this]
  · simp

lemma form_scale {m : Type} [Fintype m] (X : Matrix m m ℂ) (r : ℝ) (u : m → ℂ) :
    (star ((r : ℂ) • u) ⬝ᵥ (X *ᵥ ((r : ℂ) • u))).re = r ^ 2 * (star u ⬝ᵥ (X *ᵥ u)).re := by
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    show star (r : ℂ) = r from Complex.conj_ofReal r, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- **Step 4** (proof of Proposition 9.2): on the count for the decoupled resolvent and the block norms, a direction
of `Mₓ` below `τ` has probability at most `(1 + 2/δ)^{2M} (e ε²/(q c))^q`, `ε = √(τ/t) + √|𝒜ₓ| L δ`. -/
theorem step4_bound (hB : QD.M5BallClaim.Stmt) (hI : QD.CauchyInterlacing.Stmt) (hN : QD.M2NetsClaim.Stmt)
    (s : σ → σ → ℝ) (hs : ∀ a b, s a b = s b a) {z : ℂ} (hz : 0 < z.im) (x : σ) (Nx : Finset σ) (hxN : x ∉ Nx)
    (hzero : ∀ y, y ≠ x → y ∉ Nx → s y x = 0) {c : ℝ} (hc : 0 < c) (hcs : ∀ y ∈ Nx, c ≤ s y x ^ 2)
    {q : ℕ} (hq : 1 ≤ q) {t τ L δ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (hL : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ < 1) :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) {H |
      q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H (orbitalsOf M {x})) z)) (orbitalsOf M Nx)) t ∧
        (∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) ∧ eigCountAtLeast (Mx H x z) τ < M} ≤
      ENNReal.ofReal ((1 + 2 / δ) ^ (2 * M) *
        (Real.exp 1 * (√(τ / t) + √(Nx.card) * L * δ) ^ 2 / (q * c)) ^ q) := by
  classical
  set sd : σ × Fin M → σ × Fin M → ℝ := fun a b => s a.1 b.1 with hsd
  set I := orbitalsOf M ({x} : Finset σ) with hI'
  set A := orbitalsOf M Nx with hA
  have hEm := measurableSet_step4 (M := M) z x Nx q t τ L
  rw [gaussMatLaw, Measure.map_apply (continuous_gauss _).measurable hEm]
  set p := colPair (Iᶜ) I with hp
  refine noise_le_of_sections p ((continuous_gauss sd).measurable hEm) fun y => ?_
  set R₀ := matResolvent (decouple (gaussMatOfNoise sd (joinNoise p 0 y)) I) z with hR₀
  have hG : ∀ f, matResolvent (decouple (gaussMatOfNoise sd (joinNoise p f y)) I) z = R₀ := fun f => by
    rw [hR₀, decouple_joinNoise_site sd I f 0 y]
  set C₀ := compress (matImPart R₀) A with hC₀
  have hHerm : ∀ g, (gaussMatOfNoise sd g).IsHermitian := fun g => gauss_isHermitian (fun a b => hs _ _) g
  by_cases hcount : q ≤ eigCountAtLeast C₀ t
  swap
  · have : {f | joinNoise p f y ∈ gaussMatOfNoise sd ⁻¹' {H : Matrix (σ × Fin M) (σ × Fin M) ℂ |
        q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H I) z)) A) t ∧
          (∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) ∧ eigCountAtLeast (Mx H x z) τ < M}} = ∅ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hG f, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h hcount
    rw [this, measure_empty]
    exact bot_le
  obtain ⟨V, hV, d, hd, hCV⟩ := exists_frame_of_count ((isHermitian_matImPart R₀).submatrix _) hcount
  obtain ⟨N, hNet, hNcard⟩ := (hN M δ hδ hδ1).1
  set T : Matrix (Fin q) (σ × Fin M) ℂ := Vᴴ * (incl A)ᴴ with hT
  have hTT : Tᴴᴴ * Tᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (incl A)ᴴ, incl_conjTranspose_mul_incl,
      Matrix.one_mul]
    exact hV
  set ε := √(τ / t) + √(Nx.card) * L * δ with hε
  have hε0 : 0 < ε := by
    have : 0 < √(τ / t) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hpos₀ : ∀ v : ↥A → ℂ, 0 ≤ (star v ⬝ᵥ (C₀ *ᵥ v)).re := fun v => by
    rw [hC₀, compress_eq, ← star_dot_mulVec', form_matImPart_resolvent (isHermitian_decouple (hHerm _) I) hz,
      Complex.ofReal_re]
    positivity
  -- the section lies in the union of the net tests
  have hsub : {f | joinNoise p f y ∈ gaussMatOfNoise sd ⁻¹' {H : Matrix (σ × Fin M) (σ × Fin M) ℂ |
        q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H I) z)) A) t ∧
          (∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) ∧ eigCountAtLeast (Mx H x z) τ < M}} ⊆
      ⋃ w ∈ N, {f | ∑ i, ‖(T *ᵥ colLin sd (Iᶜ) I (extSite x (w : Fin M → ℂ)) (joinNoise p f y)) i‖ ^ 2 ≤ ε ^ 2} := by
    intro f hf
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hG f] at hf
    obtain ⟨-, hnorm, hlow⟩ := hf
    set H := gaussMatOfNoise sd (joinNoise p f y) with hH
    have hHz : ∀ c' : σ × Fin M, c'.1 ≠ x → c'.1 ∉ Nx → ∀ o, H c' (x, o) = 0 := fun c' h1 h2 o => by
      change gaussMatOfNoise sd (joinNoise p f y) c' (x, o) = 0
      simp only [gaussMatOfNoise, hsd, hzero _ h1 h2]
      simp
    have hMx : Mx H x z = (WX H x)ᴴ * matImPart R₀ * WX H x := by rw [Mx, hG f]
    have hMxH : (Mx H x z).IsHermitian := by
      rw [hMx]; exact Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_matImPart _)
    -- a direction below `τ`
    obtain ⟨u, hu⟩ : ∃ u : Fin M → ℂ, (star u ⬝ᵥ (Mx H x z *ᵥ u)).re < τ * (star u ⬝ᵥ u).re := by
      by_contra hcon
      push Not at hcon
      have := count_of_frame hI hMxH (1 : Matrix (Fin M) (Fin M) ℂ) (by simp) (t := τ) fun v => by
        simpa only [Matrix.one_mulVec] using hcon v
      omega
    have hform : ∀ v : Fin M → ℂ, (star v ⬝ᵥ (Mx H x z *ᵥ v)).re =
        (star (WX H x *ᵥ v) ⬝ᵥ (matImPart R₀ *ᵥ (WX H x *ᵥ v))).re := fun v => by
      rw [hMx, star_dot_mulVec]
    have hu0 : 0 < QD.Lib.nv u := by
      rcases (norm_nonneg (WithLp.toLp 2 u)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 : (star u ⬝ᵥ u).re = 0 := by rw [← nv_sq, QD.Lib.nv, ← h]; ring
        rw [h1, mul_zero, hform, form_matImPart_resolvent (isHermitian_decouple (hHerm _) I) hz,
          Complex.ofReal_re] at hu
        have : 0 ≤ z.im * ∑ c', ‖(R₀ *ᵥ (WX H x *ᵥ u)) c'‖ ^ 2 := by positivity
        rw [hR₀] at this
        linarith
    -- the normalized direction
    set r := (QD.Lib.nv u)⁻¹ with hr
    set û : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 ((r : ℂ) • u) with hû
    have hûn : ‖û‖ = 1 := by
      rw [hû, WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_mul_cancel₀ hu0.ne'
    have hûf : (star (û : Fin M → ℂ) ⬝ᵥ (Mx H x z *ᵥ (û : Fin M → ℂ))).re < τ := by
      change (star ((r : ℂ) • u) ⬝ᵥ (Mx H x z *ᵥ ((r : ℂ) • u))).re < τ
      rw [form_scale]
      have h1 : r ^ 2 * (star u ⬝ᵥ u).re = 1 := by rw [← nv_sq, hr, ← mul_pow, inv_mul_cancel₀ hu0.ne', one_pow]
      calc r ^ 2 * (star u ⬝ᵥ (Mx H x z *ᵥ u)).re < r ^ 2 * (τ * (star u ⬝ᵥ u).re) :=
            mul_lt_mul_of_pos_left hu (by positivity)
        _ = τ := by rw [mul_left_comm, h1, mul_one]
    -- the frame bound
    have hsupp : ∀ v : Fin M → ℂ, ∀ c' ∉ A, (WX H x *ᵥ v) c' = 0 := fun v c' hc' => by
      have hc'' : c'.1 ∉ Nx := fun h => hc' (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
      by_cases hcx : c'.1 = x
      · simp [WX, Matrix.mulVec, dotProduct, hcx]
      · simp [WX, Matrix.mulVec, dotProduct, hcx, hHz c' hcx hc'']
    have hframe : ∀ v : Fin M → ℂ, t * QD.Lib.nv (T *ᵥ (WX H x *ᵥ v)) ^ 2 ≤
        (star v ⬝ᵥ (Mx H x z *ᵥ v)).re := fun v => by
      set g := (incl A)ᴴ *ᵥ (WX H x *ᵥ v) with hg
      have h1 := form_ge_of_frame ((isHermitian_matImPart R₀).submatrix _) hpos₀ hV hd hCV g
      have h2 : T *ᵥ (WX H x *ᵥ v) = Vᴴ *ᵥ g := by rw [hT, ← Matrix.mulVec_mulVec]
      rw [h2, nv_sq]
      refine h1.trans (le_of_eq ?_)
      have e1 : star (WX H x *ᵥ v) ⬝ᵥ (matImPart R₀ *ᵥ (WX H x *ᵥ v)) = star g ⬝ᵥ (C₀ *ᵥ g) := by
        conv_lhs => rw [← incl_supported A _ (hsupp v)]
        rw [star_dot_mulVec', ← compress_eq]
      rw [hform, e1]
      rfl
    have hTû : QD.Lib.nv (T *ᵥ (WX H x *ᵥ (û : Fin M → ℂ))) < √(τ / t) := by
      have h1 := (hframe _).trans_lt hûf
      have h2 : QD.Lib.nv (T *ᵥ (WX H x *ᵥ (û : Fin M → ℂ))) ^ 2 < τ / t := by rw [lt_div_iff₀ ht]; linarith
      exact Real.lt_sqrt (norm_nonneg _) |>.2 h2
    -- the net point
    obtain ⟨w, hwN, hw⟩ := hNet.2 û hûn
    refine Set.mem_biUnion hwN ?_
    simp only [Set.mem_ofPred_eq]
    rw [colLin_site, ← hH]
    have hsplit : WX H x *ᵥ (w : Fin M → ℂ) = WX H x *ᵥ (û : Fin M → ℂ) + WX H x *ᵥ ((w - û : EuclideanSpace ℂ (Fin M)) :
        Fin M → ℂ) := by
      rw [← Matrix.mulVec_add]
      congr 1
      simp
    have hcontr : ∀ v, QD.Lib.nv (T *ᵥ v) ≤ QD.Lib.nv v := fun v => by
      have := nv_conj_le hTT v
      rwa [Matrix.conjTranspose_conjTranspose] at this
    have hdiff : QD.Lib.nv (WX H x *ᵥ ((w - û : EuclideanSpace ℂ (Fin M)) : Fin M → ℂ)) ≤ √(Nx.card) * L * δ := by
      refine (nv_WX_le H x Nx hxN hHz hL hnorm _).trans ?_
      have : QD.Lib.nv ((w - û : EuclideanSpace ℂ (Fin M)) : Fin M → ℂ) ≤ δ := by
        change ‖w - û‖ ≤ δ
        rw [norm_sub_rev]; exact hw
      have h0 : 0 ≤ √(Nx.card : ℝ) * L := by positivity
      exact mul_le_mul_of_nonneg_left this h0
    have hle : QD.Lib.nv (T *ᵥ (WX H x *ᵥ (w : Fin M → ℂ))) ≤ ε := by
      rw [hsplit, Matrix.mulVec_add]
      refine (nv_add_le _ _).trans ?_
      have := (hcontr _).trans hdiff
      rw [hε]
      linarith
    have h0 := norm_nonneg (WithLp.toLp 2 (T *ᵥ (WX H x *ᵥ (w : Fin M → ℂ))))
    change 0 ≤ QD.Lib.nv _ at h0
    have hsq := pow_le_pow_left₀ h0 hle 2
    rw [QD.Lib.nv, nsq_toLp, nsq] at hsq
    exact hsq
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_ofReal (a := (Real.exp 1 * ε ^ 2 / (q * c)) ^ q) fun w hw => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hNcard (by positivity)))
  have hσ : 0 < √c := Real.sqrt_pos.2 hc
  have hRB : Disjoint (Iᶜ) I := disjoint_compl_left
  have hcov : ∀ v : Fin q → ℂ, √c ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤
      ∑ a ∈ Iᶜ, (∑ b ∈ I, sd a b ^ 2 * ‖extSite x (w : Fin M → ℂ) b‖ ^ 2) * ‖(Tᴴ *ᵥ v) a‖ ^ 2 := by
    intro v
    have hw1 : ∑ o, ‖(w : Fin M → ℂ) o‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hNet.1 w hw, one_pow]
    have hinner : ∀ a : σ × Fin M, ∑ b ∈ I, sd a b ^ 2 * ‖extSite x (w : Fin M → ℂ) b‖ ^ 2 = s a.1 x ^ 2 := by
      intro a
      rw [hI', orbitalsOf, Finset.sum_product, Finset.sum_singleton]
      simp only [hsd, extSite, ↓reduceIte]
      rw [← Finset.mul_sum, hw1, mul_one]
    simp only [hinner]
    have hTv : Tᴴ *ᵥ v = incl A *ᵥ (V *ᵥ v) := by
      rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec]
    have hAI : A ⊆ Iᶜ := fun a ha => by
      rw [Finset.mem_compl, mem_site]
      intro h
      exact hxN (h ▸ (Finset.mem_product.1 ha).1)
    calc √c ^ 2 * ∑ i, ‖v i‖ ^ 2 = c * ∑ k : A, ‖(V *ᵥ v) k‖ ^ 2 := by
          rw [Real.sq_sqrt hc.le, show ∑ i, ‖v i‖ ^ 2 = nsq v from rfl,
            show ∑ k : A, ‖(V *ᵥ v) k‖ ^ 2 = nsq (V *ᵥ v) from rfl, nsq_mulVec_of_isometry hV]
      _ ≤ ∑ k : A, s k.1.1 x ^ 2 * ‖(Tᴴ *ᵥ v) k.1‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hTv, incl_mulVec_apply]
          exact mul_le_mul_of_nonneg_right (hcs _ (Finset.mem_product.1 k.2).1) (sq_nonneg _)
      _ = ∑ a ∈ A, s a.1 x ^ 2 * ‖(Tᴴ *ᵥ v) a‖ ^ 2 := Finset.sum_coe_sort A fun a => s a.1 x ^ 2 * ‖(Tᴴ *ᵥ v) a‖ ^ 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAI fun a _ _ => by positivity
  have key := col_ball_le hB sd hRB (extSite x (w : Fin M → ℂ)) T hσ hε0 (by simpa using hq) hcov y
  rw [Fintype.card_fin, Real.sq_sqrt hc.le] at key
  exact key

end QD.M5Directions
