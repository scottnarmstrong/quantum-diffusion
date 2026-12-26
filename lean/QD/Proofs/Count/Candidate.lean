module

public import QD.Lib.CompressResolvent
public import QD.Lib.PrincipalMinors
public import QD.Proofs.Count.Paths
public import QD.Lib.ExteriorProb
public import QD.Statements.M5.M5Minors
public import QD.Statements.M5.M5PositiveClaim
public import QD.Statements.M5.M5Prescribed
public import QD.Statements.M5.Products

/-!
# Proposition 13.3, Steps 2-4: one candidate set of coordinates

For a candidate set `𝓔` of `m` coordinates, outside an exceptional set of small measure, a
large principal minor of `Im G` on `𝓔` gives `λ_{k_* M}([Im G]_{𝒜𝒜}) ≥ e^{-ν_* Θ}`: interlacing and Proposition 9.3 give many
large
eigenvalues of `Γ` on the region, and Proposition 9.9 turns them into a lower bound for the determinant on the prescribed sites.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal ComplexOrder

namespace QD.Count

open QD.Lib.ExteriorProb QD.Lib.PathRegion QD.Lib.PrincipalMinors QD.Lib.RegionPaths

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Γ = -Im 𝒴_{𝓘𝓘}⁻¹` is positive semidefinite. -/
lemma posSemidef_compressionGamma {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (I : Finset ι) : (compressionGamma H z I).PosSemidef := by
  set Y := compressedResolvent H z I with hY
  have hYu : IsUnit Y.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.CompressResolvent.isUnit_compress_resolvent I hH hz)
  set K := compressionInverse H z I with hK
  have hKY : Y * K = 1 := Matrix.mul_nonsing_inv _ hYu
  have hW : (matImPart Y).PosSemidef := by
    have hR : (matImPart (matResolvent H z)).PosSemidef := by
      have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
      unfold matResolvent
      rw [h]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hz.le)
    rw [hY, compressedResolvent, QD.Lib.ImaginaryTools.matImPart_compress]
    exact hR.conjTranspose_mul_mul_same _
  have e : compressionGamma H z I = Kᴴ * matImPart Y * K := by
    have h1 : Kᴴ * Yᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hKY, Matrix.conjTranspose_one]
    have h2 : Kᴴ * (Y - Yᴴ) * K = Kᴴ - K := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hKY, Matrix.mul_one, h1, Matrix.one_mul]
    unfold compressionGamma matImPart
    rw [← hK, Matrix.mul_smul, Matrix.smul_mul, h2, ← smul_neg, neg_sub]
  rw [e]
  exact hW.conjTranspose_mul_mul_same _

/-- The conclusion of the count on the prescribed sites. -/
def CountHolds (𝒜 : Finset (Fin 3 → ℤ)) (kStar : ℕ) (τ : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ V : Matrix (Λ × Fin M) (Fin (kStar * M)) ℂ, orbProjSet M 𝒜 * V = V ∧ Vᴴ * V = 1 ∧
    Matrix.PosSemidef (Vᴴ * A * V - (τ : ℂ) • 1)

/-! The constants of (9.2) and of Proposition 9.9 for the nearest-neighbour graphs (degree at most `27`), variances
in `[c_*, 1]` and `|z| ≤ 3`. -/

section Constants

variable {cstar : ℝ} (hcs : 0 < cstar) (hcs1 : cstar ≤ 1)

/-- The constant of (9.2). -/
noncomputable def momConst (h : QD.M5Minors.Stmt) : ℝ :=
  (h cstar 1 3 hcs hcs1 27).choose

/-- The number of orbitals from which (9.2) holds. -/
noncomputable def momStart (h : QD.M5Minors.Stmt) : ℕ :=
  (h cstar 1 3 hcs hcs1 27).choose_spec.2.choose

/-- The constant of Proposition 9.9. -/
noncomputable def prescConst (h : QD.M5Prescribed.Stmt) : ℝ :=
  (h cstar 1 3 hcs hcs1 27).choose

/-- The number of orbitals from which Proposition 9.9 holds. -/
noncomputable def prescStart (h : QD.M5Prescribed.Stmt) : ℕ :=
  (h cstar 1 3 hcs hcs1 27).choose_spec.2.choose

lemma momConst_pos (h : QD.M5Minors.Stmt) : 0 < momConst hcs hcs1 h :=
  (h cstar 1 3 hcs hcs1 27).choose_spec.1

lemma prescConst_pos (h : QD.M5Prescribed.Stmt) : 0 < prescConst hcs hcs1 h :=
  (h cstar 1 3 hcs hcs1 27).choose_spec.1

end Constants

lemma card_presc_lt (M kStar : ℕ) (hM : 1 ≤ M) :
    M * kStar ^ 3 + (kStar + 1) * M < 50 * (kStar + 1) ^ 4 * M := by
  have h1 : kStar ^ 3 ≤ (kStar + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ _) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num))
  have h2 : kStar + 1 ≤ (kStar + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : 0 < (kStar + 1) ^ 4 := pow_pos (Nat.succ_pos _) 4
  have h4 : M * kStar ^ 3 + (kStar + 1) * M ≤ 2 * ((kStar + 1) ^ 4 * M) := by
    rw [two_mul, mul_comm M]
    exact Nat.add_le_add (Nat.mul_le_mul_right M h1) (Nat.mul_le_mul_right M h2)
  have h5 : 0 < (kStar + 1) ^ 4 * M := Nat.mul_pos h3 hM
  rw [mul_assoc]
  omega

/-- **Steps 2-4 of Proposition 13.3** for one candidate set `𝓔` of coordinates. -/
theorem candidate (hMinors : QD.M5Minors.Stmt) (hPresc : QD.M5Prescribed.Stmt) (hI : QD.CauchyInterlacing.Stmt)
    (hE : QD.ExteriorPowerFormula.Stmt) (hP : QD.Paths.Stmt) (hProd : QD.Products.Stmt) (hPos : QD.M5PositiveClaim.Stmt) {kStar : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ kStar)
    {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {L w : ℕ} (hw : kStar + 2 ≤ w) (hwL : w ≤ L)
    (hΛ : ∀ t ∈ Fintype.piFinset fun _ => Finset.range L, siteAt c ε t ∈ Λ)
    {𝒜 : Finset (Fin 3 → ℤ)} (h𝒜 : QD.M8.IsPrescribedSites c ε w kStar 𝒜)
    {cstar : ℝ} (hcs : 0 < cstar) (hcs1 : cstar ≤ 1) (hMm : momStart hcs hcs1 hMinors ≤ M)
    (hMp : prescStart hcs hcs1 hPresc ≤ M) (sd : Λ × Fin M → Λ × Fin M → ℝ)
    (hlaw : M5.IsBlockGaussianLaw (nnGraph Λ) cstar 1 M (gaussMatLaw sd)) {z : ℂ} (hz : 0 < z.im) (hzn : ‖z‖ ≤ 3)
    {cdet Θ ν : ℝ} (hcdet : 0 < cdet) (hΘ : 0 < Θ) (hν : (10 * ((kStar : ℝ) + 1) + 5) * cdet < ν)
    (E : Finset (Λ × Fin M)) (hEcard : E.card = 100 * (kStar + 1) ^ 4 * M)
    (hEbox : ∀ p ∈ E, p.1.1 ∈ QD.M8.orientedBox c ε 0 L) {δ : ℝ}
    (hδ : Real.exp (cdet * M * Θ) ^ 3 * Real.exp (-(10 * cdet * Θ)) ^ (50 * (kStar + 1) ^ 4 * M + 1) < δ) :
    ∃ Bad : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      gaussMatLaw sd Bad ≤ ENNReal.ofReal
        (2 * Real.exp (M * (momConst hcs hcs1 hMinors *
              ((w : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)))) - cdet * M * Θ / 8) +
          Real.exp (M * (((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) +
            prescConst hcs hcs1 hPresc * ((w : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)))) -
              cdet * M * Θ / 4)) ∧
      ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian → H ∉ Bad →
        δ ≤ (principalMinor (matImPart (matResolvent H z)) E).re →
          CountHolds 𝒜 kStar (Real.exp (-(ν * Θ))) (matImPart (matResolvent H z)) := by
  classical
  set μ := gaussMatLaw sd with hμ
  set Cm := momConst hcs hcs1 hMinors with hCmdef
  set Cp := prescConst hcs hcs1 hPresc with hCpdef
  have hCm : 0 ≤ Cm := (momConst_pos hcs hcs1 hMinors).le
  have hCp : 0 ≤ Cp := (prescConst_pos hcs hcs1 hPresc).le
  set m := 100 * (kStar + 1) ^ 4 * M with hm
  set m' := 50 * (kStar + 1) ^ 4 * M with hm'
  have hmm' : m = m' + m' := by rw [hm, hm']; ring
  have hm'1 : 1 ≤ m' := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 4)) hM
  -- the region
  set T := (Fintype.piFinset fun _ : Fin 3 => Finset.range L).filter fun t => ∃ p ∈ E, siteAt c ε t = p.1.1 with hT
  have hTcard : T.card ≤ m := by
    rw [← hEcard]
    refine le_trans (Finset.card_le_card_of_injOn (t := E.image fun p => p.1.1) (siteAt c ε) (fun t ht => ?_)
      (siteAt_injective hε).injOn) Finset.card_image_le
    obtain ⟨p, hp, e⟩ := (Finset.mem_filter.1 ht).2
    exact Finset.mem_image.2 ⟨p, hp, e.symm⟩
  have hTL : ∀ τ ∈ T, ∀ i, τ i < L := fun τ hτ i =>
    Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hτ).1 i)
  obtain ⟨O, hO⟩ : ∃ O : Finset Λ, O = regionSites Λ c ε (region L w T) := ⟨_, rfl⟩
  set K := orbitalsOf M O with hK
  have hOcard : O.card ≤ w ^ 3 * (1 + m * (3 * L)) := by
    rw [hO]
    refine (card_regionSites_le _ _ _).trans ((card_region_le hTL).trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hTcard) 1)
  have hOR : (O.card : ℝ) ≤ (w : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)) := by
    have := (Nat.cast_le (α := ℝ)).2 hOcard
    simpa only [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using this
  have hKcard : K.card = M * O.card := by
    rw [hK, orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hEK : ∀ p ∈ E, p ∈ K := by
    intro p hp
    rw [hK, mem_orbitalsOf, hO, mem_regionSites]
    have h := hEbox p hp
    rw [orientedBox_zero, Finset.mem_image] at h
    obtain ⟨t, ht, e⟩ := h
    have htT : t ∈ T := Finset.mem_filter.2 ⟨ht, p, hp, e⟩
    exact ⟨t, target_mem_region (by omega) hwL htT (hTL t htT), e⟩
  have hmK : m ≤ K.card := hEcard ▸ Finset.card_le_card hEK
  have hm'K : m' ≤ K.card := le_trans (by omega) hmK
  obtain ⟨U, hUm, hUmix, hU⟩ := exists_exterior_frame K hz hm'K
  set I := presOrbitals (M := M) O 𝒜 with hIdef
  -- the exceptional set
  set T₀ := Real.exp (cdet * M * Θ) with hT₀
  set ε₀ := Real.exp (-(cdet * M * Θ)) with hε₀
  set β := Real.exp (Cp * (M * O.card)) * ε₀ ^ (1 / 4 : ℝ) with hβ
  set p : (I ↪ Fin m') → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ := fun f H =>
    prescribedPoly (compressionInverse H z K) (compressedResolvent H z K) I ((U H).submatrix id f) with hp
  have hpm : ∀ f, Measurable (p f) := fun f =>
    measurable_prescribedPoly (measurable_compressionInverse (F := fun H => H) measurable_id z K)
      (measurable_compressedResolvent (F := fun H => H) measurable_id z K) I
      (QD.Lib.MeasurableFrame.measurable_matrix fun a b => QD.Lib.MeasurableFrame.measurable_entry hUm a (f b))
  set B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    {H | T₀ < varsigma (compressedResolvent H z K) ∨ T₀ < varsigma (compressionInverse H z K)} with hB
  set C : (I ↪ Fin m') → Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun f =>
    {H | μ {H' | ‖p f (mixMat K H' H)‖ < ε₀} ≤ ENNReal.ofReal β ∧ ‖p f H‖ < ε₀} with hC
  have hpaths : ∀ J : Finset K, J.card = m' →
      I.card = (kStar + 1) * M ∧ HasDisjointPaths (orbitalGraph (nnGraph Λ) O M) I J := fun J hJ =>
    hasDisjointPaths_region hP hε hw hwL hΛ h𝒜 O hO J (hJ ▸ card_presc_lt M kStar hM)
  have hIcard : I.card = (kStar + 1) * M := by
    obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K)) (n := m')
      (by rwa [Finset.card_univ, Fintype.card_coe])
    exact (hpaths J hJ).1
  refine ⟨B ∪ ⋃ f, C f, ?_, fun H hH hBad hdet => ?_⟩
  · have hβ0 : 0 ≤ β := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)
    have hBle : μ B ≤ ENNReal.ofReal (2 * Real.exp (M * (Cm * ((w : ℝ) ^ 3 *
        (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)))) - cdet * M * Θ / 8)) := by
      have hmom := ((hMinors cstar 1 3 hcs hcs1 27).choose_spec.2.choose_spec M hMm Λ (nnGraph Λ) (degree_le Λ)
        μ hlaw z hz hzn O).1
      have e : (hMinors cstar 1 3 hcs hcs1 27).choose = Cm := rfl
      rw [e] at hmom
      refine (measure_varsigma_le μ z K (Real.exp_pos _) hmom).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_mul, mul_div_assoc, ← Real.exp_sub]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOR hCm) (Nat.cast_nonneg (α := ℝ) M)
      have h2 : Cm * ((M : ℝ) * O.card) = (M : ℝ) * (Cm * O.card) := by ring
      linarith
    have hCle : μ (⋃ f, C f) ≤ ENNReal.ofReal (Real.exp (M * (((kStar : ℝ) + 1) *
        Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) + Cp * ((w : ℝ) ^ 3 *
        (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)))) - cdet * M * Θ / 4)) := by
      refine (measure_iUnion_fintype_le μ C).trans ?_
      refine (Finset.sum_le_card_nsmul Finset.univ _ (ENNReal.ofReal β) fun f _ =>
        measure_small_le sd K (hpm f) ε₀ _).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (Fintype.card (I ↪ Fin m') : ℝ) ≤
          Real.exp (M * (((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M))) := by
        have h1 : Fintype.card (I ↪ Fin m') ≤ m' ^ ((kStar + 1) * M) := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hIcard]
          exact Nat.descFactorial_le_pow _ _
        have h2 : (0 : ℝ) < m' := by exact_mod_cast hm'1
        refine ((Nat.cast_le (α := ℝ)).2 h1).trans_eq ?_
        have e : (m' : ℝ) = 50 * ((kStar : ℝ) + 1) ^ 4 * M := by
          rw [hm']
          push_cast
          ring
        rw [Nat.cast_pow, ← e, ← Real.exp_log h2, ← Real.exp_nat_mul, Real.log_exp]
        congr 1
        push_cast
        ring
      have hβ' : β ≤ Real.exp (M * (Cp * ((w : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)))) -
          cdet * M * Θ / 4) := by
        rw [hβ, hε₀, ← Real.exp_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOR hCp) (Nat.cast_nonneg (α := ℝ) M)
        have h2 : Cp * ((M : ℝ) * O.card) = (M : ℝ) * (Cp * O.card) := by ring
        linarith
      refine (mul_le_mul hcard hβ' hβ0 (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
    refine (measure_union_le _ _).trans ((add_le_add hBle hCle).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)]
  -- the deterministic part
  rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hBad
  obtain ⟨hHB, hHC⟩ := hBad
  rw [hB, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hHB
  obtain ⟨hςY, hςK⟩ := hHB
  set A := matImPart (matResolvent H z) with hAdef
  have hA : A.PosSemidef := by
    have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
    rw [hAdef]
    unfold matResolvent
    rw [h]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hz.le)
  set Y := compressedResolvent H z K with hY
  set W := matImPart Y with hWdef
  have hWA : W = compress A K := by
    rw [hWdef, hY, compressedResolvent, QD.Lib.ImaginaryTools.matImPart_compress,
      ← QD.Lib.ImaginaryTools.compress_eq]
  have hW : W.PosSemidef := hWA ▸ hA.submatrix _
  have hΓ := posSemidef_compressionGamma hH hz K
  set lam := eigDesc (compressionGamma H z K) m' with hlam
  -- many large eigenvalues of `Γ`
  have hlamlow : Real.exp (-(10 * cdet * Θ)) < lam := by
    by_contra hcon
    push Not at hcon
    have hlam0 : 0 ≤ lam :=
      (QD.Lib.PosProducts.eigDesc_nonneg_antitone hΓ hm'1 le_rfl (by rwa [Fintype.card_coe])).1
    set E' : Finset K := E.subtype fun q => q ∈ K with hE'
    have hEmap : E'.map (Function.Embedding.subtype _) = E := Finset.subtype_map_of_mem hEK
    have hE'card : E'.card = m := by
      rw [← hEcard, ← Finset.card_map (Function.Embedding.subtype fun q => q ∈ K), hEmap]
    have h1 : (principalMinor A E).re ≤ ∏ j ∈ Finset.Icc 1 m, eigDesc W j := by
      have h := principalMinor_le_prod hI hW E'
      rw [hE'card] at h
      refine le_trans (le_of_eq ?_) h
      rw [hWA, principalMinor_compress, hEmap]
    have h2 : ∏ j ∈ Finset.Icc 1 m, eigDesc W j ≤
        varsigma Y ^ 2 * varsigma (compressionInverse H z K) * lam ^ (m - m' + 1) :=
      (hPos _ H hH z hz K).2.2 m' m hm'1 (by omega) hmK
    have h3 : varsigma Y ^ 2 * varsigma (compressionInverse H z K) * lam ^ (m - m' + 1) ≤
        T₀ ^ 3 * Real.exp (-(10 * cdet * Θ)) ^ (m' + 1) := by
      have e : m - m' + 1 = m' + 1 := by omega
      rw [e, pow_succ T₀ 2]
      refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (QD.Lib.VarsigmaCont.vs_nonneg _) hςY 2) hςK
        (QD.Lib.VarsigmaCont.vs_nonneg _) (by positivity)) (pow_le_pow_left₀ hlam0 hcon _)
        (pow_nonneg hlam0 _) ?_
      exact mul_nonneg (pow_nonneg (Real.exp_nonneg _) 2) (Real.exp_nonneg _)
    linarith
  -- the prescribed sites
  obtain ⟨J₀, hJ₀, e, he⟩ := exists_rows hE (U H) (hU H hH).1
  obtain ⟨-, hpath⟩ := hpaths J₀ hJ₀
  rw [Fintype.card_coe, hKcard] at he
  have hkq : (kStar + 1) * M ≤ m' := by
    have := card_presc_lt M kStar hM
    omega
  obtain ⟨f, hsmall, hlow⟩ := (hPresc cstar 1 3 hcs hcs1 27).choose_spec.2.choose_spec M hMp Λ (nnGraph Λ)
    (degree_le Λ) μ hlaw z hz hzn O H hH ((kStar + 1) * M) m' (Nat.mul_pos (Nat.succ_pos _) hM) hkq
    (hKcard ▸ hm'K) I hIcard (U H) (hU H hH) J₀ e he hpath
  have hpf : ε₀ ≤ ‖p f H‖ := by
    have hg : μ {H' | ‖p f (mixMat K H' H)‖ < ε₀} ≤ ENNReal.ofReal β := by
      refine le_trans (le_of_eq (congrArg μ ?_)) (hsmall ε₀ (Real.exp_pos _))
      refine Set.ext fun H' => ?_
      simp only [Set.mem_ofPred_eq, hp, hUmix]
      rfl
    by_contra hcon
    exact hHC f ⟨hg, not_le.1 hcon⟩
  have hdetI : Real.exp (-(10 * cdet * Θ)) ^ ((kStar + 1) * M) * ε₀ ^ 2 / T₀ ^ 2 ≤ (principalMinor W I).re := by
    refine le_trans ?_ (hlow H hH rfl)
    have hς0 : 0 < varsigma (compressionInverse H z K) :=
      zero_lt_one.trans_le (QD.Lib.VarsigmaCont.one_le_vs _)
    refine div_le_div₀ (mul_nonneg (pow_nonneg (le_trans (Real.exp_nonneg _) hlamlow.le) _) (sq_nonneg _))
      (mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hlamlow.le _)
        (pow_le_pow_left₀ (Real.exp_nonneg _) hpf 2) (sq_nonneg _)
        (pow_nonneg (le_trans (Real.exp_nonneg _) hlamlow.le) _))
      (pow_pos hς0 2) (pow_le_pow_left₀ hς0.le hςK 2)
  -- the count
  have hcount : Real.exp (-(ν * Θ)) ≤ eigDesc (compress W I) (kStar * M) := by
    by_contra hcon
    push Not at hcon
    have hν0 : 0 ≤ ν := le_of_lt (lt_of_le_of_lt (mul_nonneg (by positivity) hcdet.le) hν)
    have h1 := principalMinor_le_of_small hI hW I (r := kStar * M) (M := M) (Nat.mul_pos hk hM)
      (by rw [hIcard, add_mul, one_mul]) (Real.exp_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hν0 hΘ.le))) hcon
    have h2 : varsigma W ≤ T₀ := (hProd.1 K Y hW).trans hςY
    have h3 := hdetI.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (Real.exp_nonneg _) _)))
    rw [hε₀, hT₀, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp] at h3
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 := mul_lt_mul_of_pos_right hν (mul_pos hM0 hΘ)
    push_cast at h3
    nlinarith only [h3, h4]
  obtain ⟨V, hVI, hVV, hV⟩ := exists_isometry_of_le_eigDesc hW I (r := kStar * M)
    (by rw [hIcard]; exact Nat.mul_le_mul_right M (Nat.le_succ _)) (fun _ => hcount)
  set J := QD.Lib.ImaginaryTools.incl K with hJ
  have hJJ : Jᴴ * J = 1 := QD.Lib.ImaginaryTools.incl_conjTranspose_mul_incl K
  refine ⟨J * V, ?_, ?_, ?_⟩
  · ext q i
    rw [orbProjSet, Matrix.diagonal_mul]
    by_cases hq : q.1.1 ∈ 𝒜
    · rw [ite_eq_left hq, one_mul]
    · have h0 : (J * V) q i = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hqv : q = v.1
        · have hvI : v ∉ I := fun h => hq (hqv ▸ mem_presOrbitals.1 h)
          have h := congrFun (congrFun hVI v) i
          rw [Matrix.diagonal_mul, ite_eq_right hvI, zero_mul] at h
          rw [← h, mul_zero]
        · have : J q v = 0 := Matrix.one_apply_ne hqv
          rw [this, zero_mul]
      rw [h0, mul_zero]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJJ, Matrix.one_mul, hVV]
  · have e2 : (J * V)ᴴ * A * (J * V) = Vᴴ * W * V := by
      rw [hWA, QD.Lib.ImaginaryTools.compress_eq, ← hJ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e2]
    exact hV

end QD.Count
