module

public import QD.Proofs.M5Directions.Vec
public import QD.Statements.M2.M2NetsClaim
public import QD.Lib.Eigenbasis
public import QD.Lib.OpNormBilin

/-!
# Step 3: nets and polarization

proof of Proposition 9.2. Nets of mesh `1/4` in the unit sphere of `ℂ^M` (`M2NetsClaim`). For an off-diagonal block the
bilinear forms on the net bound the operator norm by twice their maximum; for a diagonal block complex polarization
`4 u^* Z u' = ∑_k i^k (u' + i^k u)^* Z (u' + i^k u)` reduces the bilinear forms to quadratic forms at the normalized vectors
`u' + i^k u`, a fixed finite set.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M5Directions

variable {M : ℕ}

/-- The net bounds the operator norm by twice the maximum of the bilinear forms on it (`M2NetsClaim` (c), mesh `1/4`).
-/
lemma matOpNorm_le_of_net (hN : QD.M2NetsClaim.Stmt) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hNet : IsSphereNet M (1 / 4) N)
    {Z : Matrix (Fin M) (Fin M) ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ w ∈ N, ∀ w' ∈ N, ‖star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))‖ ≤ T) : matOpNorm Z ≤ 2 * T := by
  have hc := ((hN M (1 / 4) (by norm_num) (by norm_num)).2 N hNet).2.1 (by norm_num) Z
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin _ (by positivity) fun u u' hu hu' => (hc u u' hu hu').trans ?_
  have h2 : (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2 := by norm_num
  rw [h2]
  refine mul_le_mul_of_nonneg_left (Real.iSup_le (fun w => Real.iSup_le (fun w' => h w.1 w.2 w'.1 w'.2) hT) hT)
    (by norm_num)

/-- The quadratic form. -/
noncomputable def qf (Z : Matrix (Fin M) (Fin M) ℂ) (v : EuclideanSpace ℂ (Fin M)) : ℂ :=
  star (v : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (v : Fin M → ℂ))

lemma qf_add_smul (Z : Matrix (Fin M) (Fin M) ℂ) (w w' : EuclideanSpace ℂ (Fin M)) (c : ℂ) :
    qf Z (w' + c • w) = qf Z w' + c * (star (w' : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w : Fin M → ℂ))) +
      star c * (star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))) + star c * c * qf Z w := by
  simp only [qf, WithLp.ofLp_add, WithLp.ofLp_smul, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The four phases `1, i, -1, -i`. -/
def cI : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

lemma norm_cI (k : Fin 4) : ‖cI k‖ = 1 := by
  fin_cases k <;> simp [cI]

/-- Complex polarization: `4 w^* Z w' = ∑_k c_k q(w' + c_k w)` for the phases `c_k = i^k`. -/
lemma polarization (Z : Matrix (Fin M) (Fin M) ℂ) (w w' : EuclideanSpace ℂ (Fin M)) :
    4 * (star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))) = ∑ k : Fin 4, cI k * qf Z (w' + cI k • w) := by
  simp only [qf_add_smul, Fin.sum_univ_four]
  rw [show cI 0 = 1 from rfl, show cI 1 = Complex.I from rfl, show cI 2 = -1 from rfl,
    show cI 3 = -Complex.I from rfl]
  simp only [star_one, star_neg, Complex.star_def, Complex.conj_I]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

/-- The normalized polarization vector `(u' + c_k u)/‖u' + c_k u‖` (zero if the sum vanishes). -/
noncomputable def polVec (w w' : EuclideanSpace ℂ (Fin M)) (k : Fin 4) : EuclideanSpace ℂ (Fin M) :=
  ((‖w' + cI k • w‖)⁻¹ : ℂ) • (w' + cI k • w)

/-- The fixed test set of a diagonal block. -/
noncomputable def polSet (N : Finset (EuclideanSpace ℂ (Fin M))) : Finset (EuclideanSpace ℂ (Fin M)) :=
  (N ×ˢ N ×ˢ (Finset.univ : Finset (Fin 4))).image fun t => polVec t.1 t.2.1 t.2.2

lemma card_polSet (N : Finset (EuclideanSpace ℂ (Fin M))) : (polSet N).card ≤ 4 * N.card ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp [Finset.card_product]
  ring

lemma norm_polVec (w w' : EuclideanSpace ℂ (Fin M)) (k : Fin 4) : polVec w w' k = 0 ∨ ‖polVec w w' k‖ = 1 := by
  by_cases h : ‖w' + cI k • w‖ = 0
  · left
    rw [polVec, h]
    simp
  · right
    rw [polVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ h

/-- Polarization and the net bound the operator norm by eight times the maximum of the quadratic forms on `polSet N`. -/
lemma matOpNorm_le_of_pol (hN : QD.M2NetsClaim.Stmt) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hNet : IsSphereNet M (1 / 4) N)
    {Z : Matrix (Fin M) (Fin M) ℂ} {T : ℝ} (hT : 0 ≤ T) (h : ∀ p ∈ polSet N, ‖qf Z p‖ ≤ T) :
    matOpNorm Z ≤ 8 * T := by
  have h4 : ∀ w ∈ N, ∀ w' ∈ N, ‖star (w : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w' : Fin M → ℂ))‖ ≤ 4 * T := by
    intro w hw w' hw'
    have hq : ∀ k : Fin 4, ‖qf Z (w' + cI k • w)‖ ≤ 4 * T := by
      intro k
      set v := w' + cI k • w with hv
      have hp : polVec w w' k ∈ polSet N :=
        Finset.mem_image.2 ⟨(w, w', k), by simp [hw, hw'], rfl⟩
      have hvn : ‖v‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_cI, one_mul, hNet.1 w hw, hNet.1 w' hw']
        norm_num
      have e : qf Z v = ((‖v‖ ^ 2 : ℝ) : ℂ) * qf Z (polVec w w' k) := by
        by_cases h0 : ‖v‖ = 0
        · have : v = 0 := norm_eq_zero.1 h0
          rw [h0, this]
          simp [qf]
        · simp only [polVec, ← hv, qf, WithLp.ofLp_smul, star_smul, Matrix.mulVec_smul, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast h0
          field_simp
          push_cast
          ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := h _ hp
      have hv2 : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
      nlinarith [norm_nonneg (qf Z (polVec w w' k))]
    have e := polarization Z w w'
    have hsum : ‖∑ k : Fin 4, cI k * qf Z (w' + cI k • w)‖ ≤ 4 * (4 * T) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k : Fin 4, ‖cI k * qf Z (w' + cI k • w)‖ ≤ 4 * T := fun k => by
        rw [norm_mul, norm_cI, one_mul]
        exact hq k
      calc _ ≤ ∑ _k : Fin 4, 4 * T := Finset.sum_le_sum fun k _ => this k
        _ = _ := by simp
    rw [← e, norm_mul] at hsum
    simp only [Complex.norm_ofNat] at hsum
    linarith
  have := matOpNorm_le_of_net hN hNet (by positivity) h4
  linarith

lemma sum_le_ofReal {α : Type*} {s : Finset α} {f : α → ENNReal} {a : ℝ}
    (h : ∀ x ∈ s, f x ≤ ENNReal.ofReal a) : ∑ x ∈ s, f x ≤ ENNReal.ofReal (s.card * a) := by
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Step 3** (proof of Proposition 9.2): outside an event of probability `8 · 9^{4M} · 2(e/((M-1) c t T))^{M-1}`,
on the counts the block `𝒴_{xy}` (of the resolvent with at most one site `D` deleted) has norm at most `8T`. -/
theorem block_bound (hD : QD.M5Deletion.Stmt) (hB : QD.M5BallClaim.Stmt) (hI : QD.CauchyInterlacing.Stmt)
    (hN : QD.M2NetsClaim.Stmt) {σ : Type} [Fintype σ] [DecidableEq σ]
    (s : σ → σ → ℝ) (hs : ∀ x y, s x y = s y x) {z : ℂ} (hz : 0 < z.im) (hM : 16 ≤ M) (D : Finset σ)
    (hD1 : D.card ≤ 1) {x y : σ} (hx : x ∉ D) (hy : y ∉ D) {A₁ A₂ : Finset σ} (hA₁D : ∀ w ∈ A₁, w ∉ D)
    (hA₂D : ∀ w ∈ A₂, w ∉ D) {c : ℝ} (hc : 0 < c) (hA₁s : ∀ w ∈ A₁, c ≤ s w x ^ 2) (hA₂s : ∀ w ∈ A₂, c ≤ s w y ^ 2)
    {b T : ℝ} (hT : 0 < T) (hsmall : Real.exp 1 ≤ ((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T)) :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) {H | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
        8 * T < matOpNorm (block (matResolvent (decouple H (orbitalsOf M D)) z) x y)} ≤
      ENNReal.ofReal (8 * 9 ^ (4 * M) *
        (Real.exp 1 / (((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T))) ^ (M - 1)) := by
  obtain ⟨N, hNet, hNcard⟩ := (hN M (1 / 4) (by norm_num) (by norm_num)).1
  have h9 : (1 + 2 / (1 / 4 : ℝ)) = 9 := by norm_num
  rw [h9] at hNcard
  set β := (Real.exp 1 / (((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T))) ^ (M - 1) with hβ
  have hβ0 : 0 ≤ β := by
    have : 0 < ((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T) := lt_of_lt_of_le (Real.exp_pos 1) hsmall
    positivity
  set F : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) → Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
    fun u u' => {H | TripleCount z b H A₁ ∧
    TripleCount z b H A₂ ∧ T < ‖star (u : Fin M → ℂ) ⬝ᵥ
      (block (matResolvent (decouple H (orbitalsOf M D)) z) x y *ᵥ (u' : Fin M → ℂ))‖} with hF
  have hvec : ∀ u u' : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖u'‖ = 1 → (x = y → u = u') →
      gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) (F u u') ≤ ENNReal.ofReal (2 * β) := by
    intro u u' hu hu' hxy
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact vec_test hD hB hI s hs hz hM D hD1 hx hy hA₁D hA₂D hc hA₁s hA₂s hT hsmall u u' hu hu' hxy
  have hN2 : (N.card : ℝ) ^ 2 ≤ 9 ^ (4 * M) := by
    calc (N.card : ℝ) ^ 2 ≤ ((9 : ℝ) ^ (2 * M)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNcard 2
      _ = 9 ^ (4 * M) := by rw [← pow_mul]; ring_nf
  by_cases hxy : x = y
  · subst hxy
    have hsub : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
        8 * T < matOpNorm (block (matResolvent (decouple H (orbitalsOf M D)) z) x x)} ⊆ ⋃ p ∈ polSet N, F p p := by
      rintro H ⟨h1, h2, h3⟩
      by_contra hn
      simp only [Set.mem_iUnion, not_exists] at hn
      refine absurd (matOpNorm_le_of_pol hN hNet hT.le fun p hp => ?_) (not_le.2 h3)
      by_contra hp'
      exact hn p hp ⟨h1, h2, not_le.1 hp'⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_ofReal (a := 2 * β) fun p hp => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
      rcases norm_polVec t.1 t.2.1 t.2.2 with h0 | h1
      · have : F (polVec t.1 t.2.1 t.2.2) (polVec t.1 t.2.1 t.2.2) = ∅ := by
          ext H
          simp only [hF, h0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro _ _
          simp only [WithLp.ofLp_zero, star_zero, zero_dotProduct, norm_zero, hT.le]
        rw [this, measure_empty]
        exact zero_le
      · exact hvec _ _ h1 h1 fun _ => rfl
    · have hc : ((polSet N).card : ℝ) ≤ 4 * 9 ^ (4 * M) := by
        have := card_polSet N
        have h' : ((polSet N).card : ℝ) ≤ 4 * (N.card : ℝ) ^ 2 := by exact_mod_cast this
        linarith
      nlinarith
  · have hsub : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
        8 * T < matOpNorm (block (matResolvent (decouple H (orbitalsOf M D)) z) x y)} ⊆
        ⋃ t ∈ N ×ˢ N, F t.1 t.2 := by
      rintro H ⟨h1, h2, h3⟩
      by_contra hn
      simp only [Set.mem_iUnion, not_exists] at hn
      have := matOpNorm_le_of_net hN hNet hT.le fun w hw w' hw' => by
        by_contra hp'
        exact hn (w, w') (Finset.mem_product.2 ⟨hw, hw'⟩) ⟨h1, h2, not_le.1 hp'⟩
      linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_ofReal (a := 2 * β) fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 ht
      exact hvec _ _ (hNet.1 _ h1) (hNet.1 _ h2) fun h => absurd h hxy
    · have hc : ((N ×ˢ N).card : ℝ) ≤ 9 ^ (4 * M) := by
        rw [Finset.card_product, Nat.cast_mul, ← sq]
        exact hN2
      nlinarith

end QD.M5Directions
