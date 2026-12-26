module

public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Lib.SchurComplement
public import QD.Lib.ImaginaryTools
public import QD.Lib.CompressResolvent

/-!
# Proof of `QD.M5ImaginaryClaim.Stmt` (`M5ImaginaryClaim`)

§9.2: the resolvent identity gives `Im 𝒴 = (Im z) 𝒴^*𝒴 = (Im z) 𝒴𝒴^*`, block multiplication gives
the Schur formula (9.7), the identity for the imaginary part of an inverse gives (9.8), and the independence is
the independence of the Gaussian noise on disjoint sets of ordered pairs.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace QD.M5ImaginaryClaim

open QD.Lib.SchurComplement QD.Lib.ImaginaryTools QD.Lib.CompressResolvent

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ} (I : Finset ι)

omit [Fintype ι] in
lemma posSemidef_one_sub_incl : (1 - incl I * (incl I)ᴴ).PosSemidef := by
  have h : 1 - incl I * (incl I)ᴴ = Matrix.diagonal fun i => if i ∈ I then (0 : ℂ) else 1 := by
    ext i j
    have hs : (incl I * (incl I)ᴴ) i j = if i ∈ I ∧ i = j then 1 else 0 := by
      change (∑ k : I, (1 : Matrix ι ι ℂ) i k * star ((1 : Matrix ι ι ℂ) j k)) = _
      rw [Finset.sum_coe_sort I (fun k => (1 : Matrix ι ι ℂ) i k * star ((1 : Matrix ι ι ℂ) j k))]
      simp only [Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
      rw [ite_and]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [Matrix.sub_apply, hs, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ I <;> simp [hi]
    · simp [hij]
  rw [h]
  refine Matrix.PosSemidef.diagonal fun i => ?_
  dsimp only [Pi.zero_apply]
  split
  · exact le_rfl
  · exact zero_le_one

/-- (9.8). -/
lemma imaginary (hH : H.IsHermitian) (hz : 0 < z.im) :
    (compressionGamma H z I - ((z.im : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef ∧
    matImPart (compressedResolvent H z I) =
      (compressedResolvent H z I)ᴴ * compressionGamma H z I * compressedResolvent H z I ∧
    matImPart (compressedResolvent H z I) =
      compressedResolvent H z I * compressionGamma H z I * (compressedResolvent H z I)ᴴ := by
  set R := (H - z • (1 : Matrix ι ι ℂ))⁻¹ with hR
  set Y := compressedResolvent H z I with hYdef
  set K := compressionInverse H z I with hKdef
  have hY : Y = (incl I)ᴴ * R * incl I := compress_eq I R
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 (isUnit_compress_resolvent I hH hz)
  have h1 : Y * K = 1 := Matrix.mul_nonsing_inv Y hu
  have h2 : K * Y = 1 := Matrix.nonsing_inv_mul Y hu
  have h3 : Kᴴ * Yᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h4 : Yᴴ * Kᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  have g1 : compressionGamma H z I = K * matImPart Y * Kᴴ := by
    have e : K * (Y - Yᴴ) * Kᴴ = -(K - Kᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h4, Matrix.mul_one, neg_sub]
    rw [compressionGamma, ← hKdef, matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, e, smul_neg]
  have g2 : compressionGamma H z I = Kᴴ * matImPart Y * K := by
    have e : Kᴴ * (Y - Yᴴ) * K = -(K - Kᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one, neg_sub]
    rw [compressionGamma, ← hKdef, matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, e, smul_neg]
  refine ⟨?_, ?_, ?_⟩
  · set A := Rᴴ * incl I * Kᴴ with hA
    have hEA : (incl I)ᴴ * A = 1 := by
      rw [← h4, hY, hA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hG : compressionGamma H z I = (z.im : ℂ) • (Aᴴ * A) := by
      have e : matImPart Y = (incl I)ᴴ * matImPart R * incl I := matImPart_compress I R
      rw [g1, e, (matImPart_resolvent hH hz).2, ← hR, hA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    have hsub : Aᴴ * A - 1 = Aᴴ * (1 - incl I * (incl I)ᴴ) * A := by
      have e : Aᴴ * incl I = 1 := by
        have := congrArg Matrix.conjTranspose hEA
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at this
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc Aᴴ (incl I), e, Matrix.one_mul, hEA]
    rw [hG, ← smul_sub, hsub]
    exact ((posSemidef_one_sub_incl I).conjTranspose_mul_mul_same A).smul (by exact_mod_cast hz.le)
  · rw [g2]
    simp only [← Matrix.mul_assoc, h4, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [g1]
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h3, Matrix.mul_one]

end Schur

section Independence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)

/-- Under `gaussMatLaw` the block `I × I` and the remaining entries are independent. -/
lemma indepFun_gaussMatLaw (sd : ι → ι → ℝ) :
    IndepFun (fun H : Matrix ι ι ℂ => compress H I) (exteriorEntries I) (gaussMatLaw sd) := by
  have hφ : Measurable (gaussMatOfNoise sd) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    unfold gaussMatOfNoise
    fun_prop
  have hf : Measurable fun H : Matrix ι ι ℂ => compress H I :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply (j : ι)).comp (measurable_pi_apply (i : ι))
  have hg : Measurable (exteriorEntries I) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  set S : Finset (ι × ι) := I ×ˢ I with hS
  have hind : iIndepFun (fun (p : ι × ι) (g : ι × ι → ℝ) => g p) (Measure.pi fun _ : ι × ι => gaussianReal 0 1) :=
    iIndepFun_pi (μ := fun _ : ι × ι => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have h0 := hind.indepFun_finset S Sᶜ disjoint_compl_right fun p => measurable_pi_apply p
  classical
  set e₁ : (S → ℝ) → (ι × ι → ℝ) := fun u p => if h : p ∈ S then u ⟨p, h⟩ else 0 with he₁
  set e₂ : ((Sᶜ : Finset (ι × ι)) → ℝ) → (ι × ι → ℝ) := fun u p => if h : p ∈ Sᶜ then u ⟨p, h⟩ else 0 with he₂
  have m₁ : Measurable e₁ := by
    refine Measurable.of_eval fun p => ?_
    by_cases h : p ∈ S
    · simp only [he₁, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [he₁, dite_eq_right h]
      exact measurable_const
  have m₂ : Measurable e₂ := by
    refine Measurable.of_eval fun p => ?_
    by_cases h : p ∈ Sᶜ
    · simp only [he₂, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [he₂, dite_eq_right h]
      exact measurable_const
  have h1 := h0.comp (hf.comp (hφ.comp m₁)) (hg.comp (hφ.comp m₂))
  have c₁ : ((fun H => compress H I) ∘ gaussMatOfNoise sd ∘ e₁) ∘ (fun g (p : S) => g p.1) =
      (fun H => compress H I) ∘ gaussMatOfNoise sd := by
    funext g
    ext i j
    have a : ((i : ι), (j : ι)) ∈ S := Finset.mem_product.2 ⟨i.2, j.2⟩
    have b : ((j : ι), (i : ι)) ∈ S := Finset.mem_product.2 ⟨j.2, i.2⟩
    simp only [Function.comp_apply, compress, rectBlock, Matrix.submatrix_apply, gaussMatOfNoise, he₁, dite_eq_left a,
      dite_eq_left b]
  have c₂ : (exteriorEntries I ∘ gaussMatOfNoise sd ∘ e₂) ∘ (fun g (p : (Sᶜ : Finset (ι × ι))) => g p.1) =
      exteriorEntries I ∘ gaussMatOfNoise sd := by
    funext g p
    have a : (p.1.1, p.1.2) ∈ Sᶜ := Finset.mem_compl.2 fun h => p.2 (Finset.mem_product.1 h)
    have b : (p.1.2, p.1.1) ∈ Sᶜ := Finset.mem_compl.2 fun h => p.2 (Finset.mem_product.1 h).symm
    simp only [Function.comp_apply, exteriorEntries, gaussMatOfNoise, he₂, dite_eq_left a, dite_eq_left b]
  rw [c₁, c₂] at h1
  rw [gaussMatLaw, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply hφ ((hf hs).inter (hg ht)), Measure.map_apply hφ (hf hs), Measure.map_apply hφ (hg ht)]
  exact h1.measure_inter_preimage_eq_mul s t hs ht

end Independence

/-- Proof of the text claim `M5ImaginaryClaim`. -/
theorem proof : QD.M5ImaginaryClaim.Stmt := by
  constructor
  · intro ι _ _ H hH z hz I
    have h := imaginary I hH hz
    exact ⟨isUnit_sub_smul hH hz, isUnit_sub_smul (hH.submatrix _) hz, isUnit_compress_resolvent I hH hz,
      schur I hH hz, h.1, h.2.1, h.2.2, fun H₂ hH₂ he => gamma_eq_of_exterior I hH hz hH₂ he⟩
  · intro σ _ _ G cg Cg M μ hμ Ω
    obtain ⟨v, -, -, -, -, rfl⟩ := hμ
    exact indepFun_gaussMatLaw _ _

end QD.M5ImaginaryClaim
