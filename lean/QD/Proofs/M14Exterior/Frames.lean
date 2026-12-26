module

public import QD.Defs.M5.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import QD.Lib.ImaginaryTools

/-!
# Lemma 19.6: orthonormal frames in a kernel

An `m`-column orthonormal frame can be chosen orthogonally to `p ≤ m` linear conditions with `m - p` columns
(`exists_isometry_ker`): this is how the counts lose one dimension per condition (proof of Lemma 19.6).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

/-- **Orthonormal frames in a kernel**: for a matrix `C` with at most `p ≤ m` rows there are `m - p` orthonormal vectors in
`ℂ^m` killed by `C`. -/
lemma exists_isometry_ker {m p : ℕ} {κ : Type*} [Fintype κ] (C : Matrix κ (Fin m) ℂ) (hp : Fintype.card κ ≤ p)
    (hpm : p ≤ m) : ∃ T : Matrix (Fin m) (Fin (m - p)) ℂ, Tᴴ * T = 1 ∧ C * T = 0 := by
  classical
  set f := Matrix.toEuclideanLin C with hf
  set W := LinearMap.ker f with hW
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank ℂ (LinearMap.range f) ≤ Fintype.card κ := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have hdim : m - p ≤ Module.finrank ℂ W := by
    change m - p ≤ Module.finrank ℂ (LinearMap.ker f)
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrank
    omega
  set b := stdOrthonormalBasis ℂ W with hb
  set v : Fin (m - p) → EuclideanSpace ℂ (Fin m) := fun j =>
    ((b (Fin.castLE hdim j) : W) : EuclideanSpace ℂ (Fin m)) with hv
  have hvo : ∀ i j, inner ℂ (v i) (v j) = if i = j then 1 else 0 := by
    intro i j
    rw [hv, ← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]
    simp only [(Fin.castLE_injective hdim).eq_iff]
  have hker : ∀ j, C *ᵥ (v j).ofLp = 0 := by
    intro j
    have h : (v j) ∈ LinearMap.ker f := (b (Fin.castLE hdim j)).2
    rw [LinearMap.mem_ker, hf] at h
    have := congrArg WithLp.ofLp h
    simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using this
  refine ⟨Matrix.of fun i j => (v j).ofLp i, ?_, ?_⟩
  · ext j k
    have h := hvo j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp [dotProduct, Matrix.conjTranspose_apply, mul_comm]
  · ext i j
    have h := congrFun (hker j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- The projection onto the coordinates `K`. -/
def projOn {R : Type*} [DecidableEq R] (K : Finset R) : Matrix R R ℂ :=
  Matrix.diagonal fun r => if r ∈ K then 1 else 0

section Ball

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [Fintype R] in
open QD.Lib.ImaginaryTools in
lemma incl_mul_conjTranspose (K : Finset R) : incl K * (incl K)ᴴ = projOn K := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ K
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · by_cases hij : i = j
      · subst hij
        simp [incl, projOn, hi, Matrix.one_apply]
      · simp [incl, projOn, Matrix.one_apply, hij, Ne.symm hij]
    · intro k _ hk
      have : ¬ (i = (k : R)) := fun e => hk (Subtype.ext e.symm)
      simp [incl, Matrix.one_apply, this]
    · simp
  · have h0 : ∀ k : K, incl K i k * (incl K)ᴴ k j = 0 := by
      intro k
      have : ¬ (i = (k : R)) := fun e => hi (e ▸ k.2)
      simp [incl, Matrix.one_apply, this]
    rw [Finset.sum_eq_zero fun k _ => h0 k]
    by_cases hij : i = j
    · subst hij
      simp [projOn, hi]
    · simp [projOn, hij]

/-- **The frame for the Gaussian ball estimate** (proof of Lemma 19.6). Let `F` be orthonormal eigenvectors
of the compression of `A = B^*B` to `K`, with eigenvalues `d_i ≥ τ`. Then there is an orthonormal frame `V` with one column
fewer, orthogonal to a given vector `y`, on which `B P_K B^*` is at least `τ`: the vectors `B F_i/√d_i` are orthonormal
eigenvectors of `B P_K B^*`, and projecting orthogonally to `y` loses one direction. -/
lemma exists_ball_frame (B : Matrix R R ℂ) (K : Finset R) {m : ℕ} (hm : 1 ≤ m) (F : Matrix K (Fin m) ℂ)
    (hF : Fᴴ * F = 1) (d : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ) (hd : ∀ i, τ ≤ d i)
    (hAF : compress (Bᴴ * B) K * F = F * Matrix.diagonal fun i => (d i : ℂ)) (y : R → ℂ) :
    ∃ V : Matrix R (Fin (m - 1)) ℂ, Vᴴ * V = 1 ∧ Vᴴ *ᵥ y = 0 ∧
      (Vᴴ * B * projOn K * Bᴴ * V - (τ : ℂ) • 1).PosSemidef := by
  classical
  set E := QD.Lib.ImaginaryTools.incl K with hE
  set A := Bᴴ * B with hA
  have hAh : Aᴴ = A := by rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEE : Eᴴ * E = 1 := QD.Lib.ImaginaryTools.incl_conjTranspose_mul_incl K
  have hcomp : Eᴴ * A * E * F = F * Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← QD.Lib.ImaginaryTools.compress_eq]
    exact hAF
  have hd0 : ∀ i, 0 < d i := fun i => hτ.trans_le (hd i)
  set Dg := Matrix.diagonal (fun i => (d i : ℂ)) with hDg
  set Dh := Matrix.diagonal (fun i => (((√(d i))⁻¹ : ℝ) : ℂ)) with hDh
  have hDhh : Dhᴴ = Dh := by
    rw [hDh, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hDgh : Dgᴴ = Dg := by
    rw [hDg, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hDhDgDh : Dh * Dg * Dh = 1 := by
    rw [hDh, hDg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 : (√(d i))⁻¹ * d i * (√(d i))⁻¹ = 1 := by
      have hs : √(d i) * √(d i) = d i := Real.mul_self_sqrt (hd0 i).le
      rw [show (√(d i))⁻¹ * d i * (√(d i))⁻¹ = d i / (√(d i) * √(d i)) by ring, hs]
      exact div_self (hd0 i).ne'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]
  have hDhDgDgDh : Dh * Dg * Dg * Dh = Dg := by
    rw [hDh, hDg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have h1 : (√(d i))⁻¹ * d i * d i * (√(d i))⁻¹ = d i := by
      have hs : √(d i) * √(d i) = d i := Real.mul_self_sqrt (hd0 i).le
      rw [show (√(d i))⁻¹ * d i * d i * (√(d i))⁻¹ = d i * (d i / (√(d i) * √(d i))) by ring, hs,
        div_self (hd0 i).ne', mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1]
  set U := B * E * F * Dh with hU
  have hUU : Uᴴ * U = 1 := by
    have e : Uᴴ * U = Dh * Fᴴ * ((Eᴴ * A * E) * F) * Dh := by
      rw [hU, hA]
      simp only [Matrix.conjTranspose_mul, hDhh, Matrix.mul_assoc]
    have e2 : Dh * Fᴴ * (F * Dg) * Dh = Dh * (Fᴴ * F) * Dg * Dh := by simp only [Matrix.mul_assoc]
    rw [e, hcomp, e2, hF, Matrix.mul_one, hDhDgDh]
  have hUP : Uᴴ * B * projOn K * Bᴴ * U = Dg := by
    have e1 : (Eᴴ * A * E * F)ᴴ = Fᴴ * (Eᴴ * A * E) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAh, Matrix.mul_assoc]
    have e : Uᴴ * B * projOn K * Bᴴ * U = Dh * (Eᴴ * A * E * F)ᴴ * (Eᴴ * A * E * F) * Dh := by
      rw [e1, ← incl_mul_conjTranspose, ← hE, hU, hA]
      simp only [Matrix.conjTranspose_mul, hDhh, Matrix.mul_assoc]
    rw [e, hcomp, Matrix.conjTranspose_mul, hDgh]
    have e2 : Dh * (Dg * Fᴴ) * (F * Dg) * Dh = Dh * Dg * (Fᴴ * F) * Dg * Dh := by
      simp only [Matrix.mul_assoc]
    rw [e2, hF, Matrix.mul_one, hDhDgDgDh]
  -- the condition orthogonal to `Uᴴ y`
  set u := Uᴴ *ᵥ y with hu
  obtain ⟨T, hT, hCT⟩ := exists_isometry_ker (p := 1) (Matrix.of fun (_ : Fin 1) i => star (u i))
    (by simp) hm
  refine ⟨U * T, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hT]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ← hu]
    funext j
    have h := congrFun (congrFun hCT 0) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at h
    have h2 := congrArg star h
    simp only [star_sum, star_mul', star_star, star_zero] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply]
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have e : (U * T)ᴴ * B * projOn K * Bᴴ * (U * T) - (τ : ℂ) • 1 =
        Tᴴ * Matrix.diagonal (fun i => ((d i - τ : ℝ) : ℂ)) * T := by
      have e1 : (U * T)ᴴ * B * projOn K * Bᴴ * (U * T) = Tᴴ * (Uᴴ * B * projOn K * Bᴴ * U) * T := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have e2 : Matrix.diagonal (fun i => ((d i - τ : ℝ) : ℂ)) = Dg - (τ : ℂ) • 1 := by
        rw [hDg, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
        congr 1
        funext i
        push_cast
        ring
      rw [e1, hUP, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hT]
    rw [e]
    refine Matrix.PosSemidef.conjTranspose_mul_mul_same (Matrix.PosSemidef.diagonal fun i => ?_) T
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hd i))

end Ball

end QD.M14Exterior
