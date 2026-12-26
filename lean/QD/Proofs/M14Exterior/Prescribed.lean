module

public import QD.Statements.M5.M5Polynomial
public import QD.Statements.M5.M5MatchingClaim
public import QD.Lib.PrescribedAlgebra
public import QD.Lib.PrescribedMinor
public import QD.Lib.ExteriorProb
public import QD.Lib.CompressResolvent
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lemma 19.6, Step 3: the polynomial `p` is not small

Fix the exterior `H₀` of the region `Ω`, a leading frame `Υ₀` of `Φ`, rows `J₀` on which
it has a large minor, and disjoint paths from the orbitals `I` of `𝒜` to `J₀`. The ends of the paths select columns of `Υ₀`
with a large minor (`exists_columns`), `p = det 𝒦 det(Υ'^* Y P_𝒜^*)` is a combination of minors of
`𝒦 = H_{ΩΩ} + F(H₀)` (`exists_poly`, the Schur formula) whose coefficient on an allowed permutation of the complementary minor is
large (`M5MatchingClaim`), and Lemma 9.7 with Markov's inequality bounds the conditional probability that `|p| < ε`
(`exists_cols_small`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.PrescribedAlgebra QD.Lib.PrescribedMinor QD.Lib.ExteriorProb

section Constants

variable (h : QD.M5Polynomial.Stmt) {cg Cg : ℝ} (hcg : 0 < cg) (hC : cg ≤ Cg) (Δ : ℕ)

/-- The constant of Lemma 9.7 for coefficients at least `e^{-q}`. -/
noncomputable def polyConst : ℝ :=
  (h cg Cg 1 hcg hC zero_le_one Δ).choose

/-- The number of orbitals from which Lemma 9.7 holds. -/
noncomputable def polyStart : ℕ :=
  (h cg Cg 1 hcg hC zero_le_one Δ).choose_spec.2.choose

lemma polyConst_pos : 0 < polyConst h hcg hC Δ :=
  (h cg Cg 1 hcg hC zero_le_one Δ).choose_spec.1

end Constants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A Gaussian matrix with symmetric standard deviations is almost surely Hermitian. -/
lemma ae_isHermitian_gaussMatLaw {sd : ι → ι → ℝ} (hsd : ∀ a b, sd a b = sd b a) :
    ∀ᵐ H ∂(gaussMatLaw sd), H.IsHermitian := by
  have hm := (QD.Lib.GaussMatrix.continuous_gauss sd).measurable
  have hs : MeasurableSet {H : Matrix ι ι ℂ | H.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  exact (ae_map_iff hm.aemeasurable hs).2 (ae_of_all _ (QD.Lib.GaussMatrix.gauss_isHermitian hsd))

/-- The inverse of the compressed resolvent of the mixed matrix: the block of `H` plus a matrix of the exterior of `H₀`. -/
lemma compressionInverse_mixMat (I : Finset ι) {H H₀ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    compressionInverse (mixMat I H H₀) z I = compress H I +
      (-(z • (1 : Matrix I I ℂ)) - rectBlock H₀ I Iᶜ * deletedResolvent H₀ z I * rectBlock H₀ Iᶜ I) := by
  have hX := isHermitian_mixMat I hH hH₀
  have hin : compress (mixMat I H H₀) I = compress H I := by
    ext a b
    simp [compress, rectBlock, mixMat, a.2, b.2]
  have hout : compress (mixMat I H H₀) Iᶜ = compress H₀ Iᶜ := by
    ext a b
    have ha : (a : ι) ∉ I := Finset.mem_compl.1 a.2
    simp [compress, rectBlock, mixMat, ha]
  have hr : rectBlock (mixMat I H H₀) I Iᶜ = rectBlock H₀ I Iᶜ := by
    ext a b
    have hb : (b : ι) ∉ I := Finset.mem_compl.1 b.2
    simp [rectBlock, mixMat, hb]
  have hl : rectBlock (mixMat I H H₀) Iᶜ I = rectBlock H₀ Iᶜ I := by
    ext a b
    have ha : (a : ι) ∉ I := Finset.mem_compl.1 a.2
    simp [rectBlock, mixMat, ha]
  rw [QD.Lib.SchurComplement.schur I hX hz, deletedResolvent, deletedResolvent, hin, hout, hr, hl]
  abel

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] [DecidableEq σ] in
lemma card_orbitalsOf (Ω : Finset σ) : Fintype.card (orbitalsOf M Ω) = M * Ω.card := by
  rw [Fintype.card_coe]
  simp [orbitalsOf, mul_comm]

/-- **Step 3**: a choice of columns for which `p` is small with small conditional probability. -/
lemma exists_cols_small (hPoly : QD.M5Polynomial.Stmt) (hMatch : QD.M5MatchingClaim.Stmt)
    (hCB : QD.CauchyBinet.Stmt) {cg Cg : ℝ} (hcg : 0 < cg) (hC : cg ≤ Cg) {Δ : ℕ}
    (hM : polyStart hPoly hcg hC Δ ≤ M) (G : SimpleGraph σ) [DecidableRel G.Adj] (hΔ : ∀ x, G.degree x ≤ Δ)
    (sd : σ × Fin M → σ × Fin M → ℝ) (hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) {z : ℂ}
    (hz : 0 < z.im) (Ω : Finset σ) (H₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ) (hH₀ : H₀.IsHermitian) {q : ℕ}
    (hq : q ≤ M * Ω.card) (I : Finset (orbitalsOf M Ω)) (Υ₀ : Matrix (orbitalsOf M Ω) (Fin q) ℂ)
    (hΥ : Υ₀ᴴ * Υ₀ = 1) (J₀ : Finset (orbitalsOf M Ω)) (e : Fin q ≃ J₀)
    (hdet : (((M * Ω.card).choose q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ‖(Υ₀.submatrix (fun j => (e j : orbitalsOf M Ω)) id).det‖)
    (hpaths : HasDisjointPaths (orbitalGraph G Ω M) I J₀) :
    ∃ f : I ↪ Fin q, ∀ ε : ℝ, 0 < ε →
      gaussMatLaw sd {H | ‖prescribedPoly (compressionInverse (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω))
          (compressedResolvent (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω)) I (Υ₀.submatrix id f)‖ < ε} ≤
        ENNReal.ofReal (Real.exp (polyConst hPoly hcg hC Δ * (M * Ω.card)) * ε ^ (1 / 4 : ℝ)) := by
  have hn := card_orbitalsOf (M := M) Ω
  -- the ends of the paths
  obtain ⟨t, p, hfam⟩ := hpaths
  have hinj : Function.Injective fun i : I => t i := by
    intro a b hab
    by_contra hne
    refine hfam.2 a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h)) (p a.1).end_mem_support ?_
    have h3 : t a.1 = t b.1 := hab
    rw [h3]
    exact (p b.1).end_mem_support
  set g : I ↪ (orbitalsOf M Ω) := ⟨fun i => t i, hinj⟩ with hg
  set J : Finset (orbitalsOf M Ω) := Finset.univ.map g with hJ
  have hIJ : I.card = J.card := by rw [hJ, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hIJp : HasDisjointPaths (orbitalGraph G Ω M) I J :=
    ⟨t, p, fun a ha => ⟨Finset.mem_map_of_mem g (Finset.mem_univ (⟨a, ha⟩ : I)), (hfam.1 a ha).2⟩, hfam.2⟩
  obtain ⟨β, hβ⟩ := (hMatch σ G Ω M I J hIJ hIJp).1
  -- the columns
  obtain ⟨f, hf⟩ := exists_columns hCB Υ₀ hΥ (by rwa [hn]) J₀ e (by rwa [hn]) g fun i => (hfam.1 i.1 i.2).1
  refine ⟨f, fun ε hε => ?_⟩
  set U : Matrix (orbitalsOf M Ω) I ℂ := Υ₀.submatrix id f with hU
  obtain ⟨m, N, r, c, w, hev, hcoeff⟩ := exists_poly hCB I U
  set F : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ := -(z • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)) - rectBlock H₀ (orbitalsOf M Ω) (orbitalsOf M Ω)ᶜ * deletedResolvent H₀ z (orbitalsOf M Ω) *
    rectBlock H₀ (orbitalsOf M Ω)ᶜ (orbitalsOf M Ω) with hF
  have hlow : Real.exp (-(1 * ((M : ℝ) * Ω.card))) ≤ ‖(U.submatrix g id).det‖ := by
    have e1 : (M : ℝ) * Ω.card = Fintype.card (orbitalsOf M Ω) := by rw [hn, Nat.cast_mul]
    rw [one_mul, e1]
    exact hf
  have hb := ((hPoly cg Cg 1 hcg hC zero_le_one Δ).choose_spec.2.choose_spec M hM σ G hΔ (gaussMatLaw sd) hlaw Ω
    m N r c w ⟨Iᶜ, Jᶜ, β, hβ, hlow.trans_eq (hcoeff g J rfl β).symm⟩ F).2
  set P : MvPolynomial ((orbitalsOf M Ω) × (orbitalsOf M Ω)) ℂ := ∑ s, MvPolynomial.C (w s) *
    ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial ((orbitalsOf M Ω) × (orbitalsOf M Ω)) ℂ)).submatrix (r s) (c s)).det with hPd
  set Φv : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℂ := fun H =>
    MvPolynomial.eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P with hΦv
  have hΦm : Measurable Φv := by
    have h1 : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ =>
        fun ab : (orbitalsOf M Ω) × (orbitalsOf M Ω) => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2 :=
      continuous_pi fun ab => by
        simp only [Matrix.add_apply, compress, rectBlock, Matrix.submatrix_apply]
        exact (continuous_apply_apply _ _).add continuous_const
    exact ((MvPolynomial.continuous_eval P).comp h1).measurable
  obtain ⟨v, hv, -, -, -, hμ⟩ := hlaw
  have hherm : ∀ᵐ H ∂(gaussMatLaw sd), H.IsHermitian := by
    rw [hμ]
    exact ae_isHermitian_gaussMatLaw fun a b => by rw [hv]
  refine le_trans (measure_mono_ae ?_) (measure_norm_lt (gaussMatLaw sd) Φv hΦm hε hb)
  filter_upwards [hherm] with H hH hlt
  have hK := compressionInverse_mixMat (orbitalsOf M Ω) hH hH₀ hz
  rw [← hF] at hK
  have hX := isHermitian_mixMat (orbitalsOf M Ω) hH hH₀
  have hYu : IsUnit (compressedResolvent (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.CompressResolvent.isUnit_compress_resolvent _ hX hz)
  have hKu : IsUnit (compressionInverse (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω)).det :=
    (compressedResolvent (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω)).isUnit_nonsing_inv_det hYu
  have e : Φv H = prescribedPoly (compressionInverse (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω))
      (compressedResolvent (mixMat (orbitalsOf M Ω) H H₀) z (orbitalsOf M Ω)) I U := by
    rw [hΦv]
    simp only
    rw [← hK, hev _ hKu]
    congr 1
    exact Matrix.nonsing_inv_nonsing_inv _ hYu
  change ‖Φv H‖ < ε
  rw [e]
  exact hlt

end QD.M14Exterior
