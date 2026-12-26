module

public import QD.Proofs.M5Directions.Net

/-!
# Step 4: the Gaussian tail of a block

proof of Proposition 9.2: on fixed unit vectors the bilinear forms of a block of `H'` are Gaussian with variance at
most `C/M`; with a net of mesh `1/4` (`M2NetsClaim`), `P[‖H'_{yx}‖ > L] ≤ 9^{4M} · 4 exp(-L²/(64 V₀))` for entry variances at
most `V₀`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M5Directions

open QD.Lib.GaussMatrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma dot_eq_flat (H : Matrix ι ι ℂ) (W W' : ι → ℂ) :
    star W ⬝ᵥ (H *ᵥ W') = star (fun p : ι × ι => W p.1 * star (W' p.2)) ⬝ᵥ fun p => H p.1 p.2 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq ι] in
/-- The real part of a bilinear form of `H(g)` is a linear functional of the noise with `∑ c² ≤ 2 V₀`. -/
lemma tail_re (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (hsdV : ∀ a b, sd a b ^ 2 ≤ V₀) {W W' : ι → ℂ} (hW : ∑ a, ‖W a‖ ^ 2 ≤ 1) (hW' : ∑ a, ‖W' a‖ ^ 2 ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    noiseLaw (ι × ι) {g | r ≤ |(star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re|} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * (2 * V₀)))) := by
  set X : ι × ι → ℂ := fun p => W p.1 * star (W' p.2) with hX
  set c : ι × ι → ℝ := fun p => sd p.1 p.2 / 2 * ((X p + star (X (p.2, p.1))).re + (X p + star (X (p.2, p.1))).im)
    with hc
  have he : ∀ g, (star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re = ∑ p, g p * c p := fun g => by
    rw [dot_eq_flat, re_pair_gauss sd hsd]
  have hX1 : ∑ p : ι × ι, ‖X p‖ ^ 2 ≤ 1 := by
    simp only [hX, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    calc (∑ a, ‖W a‖ ^ 2) * ∑ b, ‖W' b‖ ^ 2 ≤ 1 * 1 :=
          mul_le_mul hW hW' (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      _ = 1 := by ring
  have hX2 : ∑ p : ι × ι, ‖X (p.2, p.1)‖ ^ 2 = ∑ p : ι × ι, ‖X p‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ => rfl
  have hcp : ∀ p : ι × ι, c p ^ 2 ≤ V₀ * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := by
    intro p
    set S := X p + star (X (p.2, p.1)) with hS
    have h1 : (S.re + S.im) ^ 2 ≤ 2 * ‖S‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (S.re - S.im)]
    have h2 : ‖S‖ ^ 2 ≤ 2 * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := by
      have := norm_add_le (X p) (star (X (p.2, p.1)))
      rw [norm_star] at this
      have h' := pow_le_pow_left₀ (norm_nonneg S) this 2
      nlinarith [sq_nonneg (‖X p‖ - ‖X (p.2, p.1)‖)]
    have h3 : c p ^ 2 = sd p.1 p.2 ^ 2 / 4 * (S.re + S.im) ^ 2 := by simp only [hc, ← hS]; ring
    rw [h3]
    have h4 := hsdV p.1 p.2
    have hQ : (S.re + S.im) ^ 2 ≤ 4 * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := by linarith
    calc sd p.1 p.2 ^ 2 / 4 * (S.re + S.im) ^ 2 ≤ sd p.1 p.2 ^ 2 / 4 * (4 * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = sd p.1 p.2 ^ 2 * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := by ring
      _ ≤ V₀ * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hsum : ∑ p, c p ^ 2 ≤ 2 * V₀ := by
    calc ∑ p, c p ^ 2 ≤ ∑ p : ι × ι, V₀ * (‖X p‖ ^ 2 + ‖X (p.2, p.1)‖ ^ 2) := Finset.sum_le_sum fun p _ => hcp p
      _ = V₀ * (2 * ∑ p : ι × ι, ‖X p‖ ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hX2]; ring
      _ ≤ V₀ * (2 * 1) := by gcongr
      _ = 2 * V₀ := by ring
  simp only [he]
  exact noise_tail_le c (by positivity) hsum hr

omit [DecidableEq ι] in
/-- The tail of a bilinear form of `H(g)` at vectors of norm at most one. -/
lemma tail_form (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (hsdV : ∀ a b, sd a b ^ 2 ≤ V₀) {W W' : ι → ℂ} (hW : ∑ a, ‖W a‖ ^ 2 ≤ 1) (hW' : ∑ a, ‖W' a‖ ^ 2 ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    noiseLaw (ι × ι) {g | r < ‖star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(r ^ 2) / (16 * V₀))) := by
  have hIW : ∑ a, ‖(Complex.I • W) a‖ ^ 2 ≤ 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul] using hW
  have hsub : {g | r < ‖star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')‖} ⊆
      {g | r / 2 ≤ |(star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re|} ∪
        {g | r / 2 ≤ |(star (Complex.I • W) ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    have him : (star (Complex.I • W) ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re =
        (star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).im := by
      rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_I, Complex.mul_re]
      simp
    have := Complex.norm_le_abs_re_add_abs_im (star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W'))
    by_cases h : r / 2 ≤ |(star W ⬝ᵥ (gaussMatOfNoise sd g *ᵥ W')).re|
    · exact Or.inl h
    · right
      simp only [Set.mem_ofPred_eq, him]
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have e : 2 * Real.exp (-(r / 2) ^ 2 / (2 * (2 * V₀))) = 2 * Real.exp (-(r ^ 2) / (16 * V₀)) := by
    congr 2; ring
  have h1 := tail_re sd hsd hV₀ hsdV hW hW' (r := r / 2) (by positivity)
  have h2 := tail_re sd hsd hV₀ hsdV hIW hW' (r := r / 2) (by positivity)
  rw [e] at h1 h2
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

section Sites

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- A vector at the site `x`, extended by zero. -/
def extSite (x : σ) (w : Fin M → ℂ) : σ × Fin M → ℂ := fun a => if a.1 = x then w a.2 else 0

lemma sum_extSite (x : σ) (w : Fin M → ℂ) (f : σ × Fin M → ℂ) :
    ∑ a, extSite x w a * f a = ∑ o, w o * f (x, o) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [extSite]
  · intro z _ hz
    simp [extSite, hz]
  · simp

omit [Fintype σ] in
lemma star_extSite (x : σ) (w : Fin M → ℂ) : star (extSite x w) = extSite x (star w) := by
  funext a
  simp only [extSite, Pi.star_apply]
  split_ifs <;> simp

lemma dot_block (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (w w' : Fin M → ℂ) :
    star w ⬝ᵥ (block H y x *ᵥ w') = star (extSite y w) ⬝ᵥ (H *ᵥ extSite x w') := by
  have h1 : ∀ a, (H *ᵥ extSite x w') a = ∑ o, w' o * H a (x, o) := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← sum_extSite x w' (fun b => H a b)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [star_extSite]
  conv_rhs => rw [dotProduct, sum_extSite]
  simp only [h1]
  simp only [dotProduct, Matrix.mulVec, block, Pi.star_apply]
  exact Finset.sum_congr rfl fun o _ => congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)

lemma sum_norm_extSite (x : σ) (w : EuclideanSpace ℂ (Fin M)) :
    ∑ a, ‖extSite x (w : Fin M → ℂ) a‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun o _ => by simp only [extSite, ite_true]
  · intro z _ hz
    exact Finset.sum_eq_zero fun o _ => by simp only [extSite, hz, ite_false, norm_zero]; norm_num
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- **The Gaussian tail of a block** (proof of Proposition 9.2). -/
theorem block_tail (hN : QD.M2NetsClaim.Stmt) (s : σ → σ → ℝ) (hs : ∀ x y, s x y = s y x) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (hsV : ∀ x y, s x y ^ 2 ≤ V₀) (x y : σ) {L : ℝ} (hL : 0 ≤ L) :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) {H | L < matOpNorm (block H y x)} ≤
      ENNReal.ofReal (9 ^ (4 * M) * (4 * Real.exp (-(L / 2) ^ 2 / (16 * V₀)))) := by
  obtain ⟨N, hNet, hNcard⟩ := (hN M (1 / 4) (by norm_num) (by norm_num)).1
  have h9 : (1 + 2 / (1 / 4 : ℝ)) = 9 := by norm_num
  rw [h9] at hNcard
  have hN2 : ((N ×ˢ N).card : ℝ) ≤ 9 ^ (4 * M) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    calc (N.card : ℝ) ^ 2 ≤ ((9 : ℝ) ^ (2 * M)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNcard 2
      _ = 9 ^ (4 * M) := by rw [← pow_mul]; ring_nf
  set F : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) → Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
    fun t => {H | L / 2 < ‖star (extSite y (t.1 : Fin M → ℂ)) ⬝ᵥ (H *ᵥ extSite x (t.2 : Fin M → ℂ))‖} with hF
  have hsub : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | L < matOpNorm (block H y x)} ⊆ ⋃ t ∈ N ×ˢ N, F t := by
    intro H hH
    by_contra hn
    simp only [Set.mem_iUnion, not_exists] at hn
    have := matOpNorm_le_of_net hN hNet (by positivity : 0 ≤ L / 2) fun w hw w' hw' => by
      by_contra hp'
      refine hn (w, w') (Finset.mem_product.2 ⟨hw, hw'⟩) ?_
      simp only [hF, Set.mem_ofPred_eq, ← dot_block]
      exact not_le.1 hp'
    simp only [Set.mem_ofPred_eq] at hH
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_ofReal (a := 4 * Real.exp (-(L / 2) ^ 2 / (16 * V₀))) fun t ht => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN2 (by positivity)))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 ht
  have hm : MeasurableSet (F t) := by
    refine measurableSet_lt measurable_const (Continuous.measurable ?_)
    fun_prop
  rw [gaussMatLaw, Measure.map_apply (continuous_gauss _).measurable hm]
  have e : (gaussMatOfNoise fun a b : σ × Fin M => s a.1 b.1) ⁻¹' F t = {g | L / 2 <
      ‖star (extSite y (t.1 : Fin M → ℂ)) ⬝ᵥ (gaussMatOfNoise (fun a b : σ × Fin M => s a.1 b.1) g *ᵥ
        extSite x (t.2 : Fin M → ℂ))‖} := by
    ext g
    simp only [hF, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [e]
  have hW : ∑ a, ‖extSite y (t.1 : Fin M → ℂ) a‖ ^ 2 ≤ 1 := by
    rw [sum_norm_extSite, hNet.1 _ h1]; norm_num
  have hW' : ∑ a, ‖extSite x (t.2 : Fin M → ℂ) a‖ ^ 2 ≤ 1 := by
    rw [sum_norm_extSite, hNet.1 _ h2]; norm_num
  have hL2 : 0 ≤ L / 2 := by linarith
  exact tail_form (fun a b : σ × Fin M => s a.1 b.1) (fun a b => hs a.1 b.1) hV₀ (fun a b => hsV a.1 b.1) hW hW' hL2

end Sites

end QD.M5Directions
