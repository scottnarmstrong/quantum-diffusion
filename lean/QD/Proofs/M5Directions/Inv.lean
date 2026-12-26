module

public import QD.Proofs.M5Directions.Rot
public import QD.Proofs.M5Directions.Decouple
public import QD.Statements.Background.CauchyInterlacing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rotating test vectors to coordinate vectors

proof of Proposition 9.2: "Rotate these vectors to coordinate vectors in their respective sites, which preserves the
Gaussian law and the counts on whole sites." A unit vector is the first column of a unitary matrix; the block-diagonal unitary
`V` commutes with the resolvent, the imaginary part and the deletion of whole sites, and preserves the counts on whole sites
(by interlacing for an isometry of the same dimension).
-/

@[expose] public section

open scoped Matrix

namespace QD.M5Directions

open QD.Lib.ImaginaryTools

section Eig

variable {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The ordered eigenvalues are unchanged by an isometry between spaces of the same dimension. -/
lemma eigDesc_conj (hI : QD.CauchyInterlacing.Stmt) {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Matrix n κ ℂ}
    (hU : Uᴴ * U = 1) (hc : Fintype.card κ = Fintype.card n) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Fintype.card κ) :
    eigDesc (Uᴴ * A * U) j = eigDesc A j := by
  obtain ⟨h1, h2⟩ := (hI n κ A hA).1 U hU j hj1 hj
  rw [hc, Nat.sub_self, add_zero] at h1
  exact le_antisymm h2 h1

lemma eigCount_conj (hI : QD.CauchyInterlacing.Stmt) {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Matrix n κ ℂ}
    (hU : Uᴴ * U = 1) (hc : Fintype.card κ = Fintype.card n) (t : ℝ) :
    eigCountAtLeast (Uᴴ * A * U) t = eigCountAtLeast A t := by
  unfold eigCountAtLeast
  rw [hc]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [eigDesc_conj hI hA hU hc (by omega) (by omega)]

end Eig

/-- A unit vector is the first column of a unitary matrix. -/
lemma exists_unitary_col {M : ℕ} (hM : 0 < M) (u : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) :
    ∃ U : Matrix (Fin M) (Fin M) ℂ, Uᴴ * U = 1 ∧ ∀ o, U o ⟨0, hM⟩ = u o := by
  have hv : Orthonormal ℂ (({⟨0, hM⟩} : Set (Fin M)).domRestrict fun _ => u) := by
    refine ⟨fun _ => hu, fun i j hij => absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_euclideanSpace])
  refine ⟨Matrix.of fun o j => b j o, ?_, fun o => by
    simp only [Matrix.of_apply, hb ⟨0, hM⟩ (Set.mem_singleton _)]⟩
  ext j k
  have h := orthonormal_iff_ite.1 b.orthonormal j k
  rw [PiLp.inner_apply] at h
  simp only [RCLike.inner_apply, starRingEnd_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  exact mul_comm _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

lemma blockDiag_unitary {U : σ → Matrix (Fin M) (Fin M) ℂ} (hU : ∀ x, (U x)ᴴ * U x = 1) :
    (blockDiag U)ᴴ * blockDiag U = 1 ∧ blockDiag U * (blockDiag U)ᴴ = 1 := by
  have hU' : ∀ x, U x * (U x)ᴴ = 1 := fun x => mul_eq_one_comm.1 (hU x)
  rw [blockDiag_conjTranspose, blockDiag_mul, blockDiag_mul]
  simp only [hU, hU', blockDiag_one, and_self]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma resolvent_conj {V : Matrix ι ι ℂ} (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (H : Matrix ι ι ℂ) (z : ℂ) :
    matResolvent (Vᴴ * H * V) z = Vᴴ * matResolvent H z * V := by
  have e : Vᴴ * H * V - z • (1 : Matrix ι ι ℂ) = Vᴴ * (H - z • 1) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  rw [matResolvent, matResolvent, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h1,
    Matrix.inv_eq_left_inv h2]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma matImPart_conj (V X : Matrix ι ι ℂ) : matImPart (Vᴴ * X * V) = Vᴴ * matImPart X * V := by
  simp only [matImPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

section Sites

variable {U : σ → Matrix (Fin M) (Fin M) ℂ}

omit [Fintype σ] [DecidableEq σ] in
lemma mem_orbitalsOf {D : Finset σ} {a : σ × Fin M} : a ∈ orbitalsOf M D ↔ a.1 ∈ D := by
  simp [orbitalsOf]

/-- An entry of `Vᴴ X V` at two orbitals is the form of the block between the columns of the frames. -/
lemma conj_entry (X : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (o o' : Fin M) :
    ((blockDiag U)ᴴ * X * blockDiag U) (x, o) (y, o') =
      star (fun p => U x p o) ⬝ᵥ (block X x y *ᵥ fun p => U y p o') := by
  have h := blockDiag_conj_apply (fun w => (U w)ᴴ) X x y o o'
  rw [← blockDiag_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  rw [h, Matrix.mul_apply, dotProduct]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [star_star, mul_assoc]

lemma decouple_conj (X : Matrix (σ × Fin M) (σ × Fin M) ℂ) (D : Finset σ) :
    decouple ((blockDiag U)ᴴ * X * blockDiag U) (orbitalsOf M D) =
      (blockDiag U)ᴴ * decouple X (orbitalsOf M D) * blockDiag U := by
  ext ⟨x, o⟩ ⟨y, o'⟩
  rw [decouple_apply, conj_entry, conj_entry]
  simp only [mem_orbitalsOf]
  split_ifs with h
  · have : block (decouple X (orbitalsOf M D)) x y = 0 := by
      ext p p'
      simp [block, decouple_apply, mem_orbitalsOf, h]
    rw [this, Matrix.zero_mulVec, dotProduct_zero]
  · have : block (decouple X (orbitalsOf M D)) x y = block X x y := by
      ext p p'
      simp [block, decouple_apply, mem_orbitalsOf, h]
    rw [this]

/-- The block-diagonal `V` maps the coordinates of whole sites to themselves. -/
lemma blockDiag_mul_incl (A : Finset σ) :
    blockDiag U * incl (orbitalsOf M A) = incl (orbitalsOf M A) * compress (blockDiag U) (orbitalsOf M A) := by
  ext a i
  simp only [incl, compress, rectBlock, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases ha : a ∈ orbitalsOf M A
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun x _ hx => ite_eq_right_iff.2 fun h => absurd (Subtype.ext h.symm) hx)
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun (x : orbitalsOf M A) _ => ite_eq_right_iff.2 fun (h : a = x.1) => absurd (h ▸ x.2) ha]
    simp only [blockDiag, Matrix.of_apply]
    rw [ite_eq_right_iff]
    intro h
    exact (ha (mem_orbitalsOf.2 (h ▸ mem_orbitalsOf.1 i.2))).elim

/-- The compression to whole sites of `Vᴴ X V` is a unitary conjugate of the compression of `X`. -/
lemma compress_conj (hU : ∀ x, (U x)ᴴ * U x = 1) (X : Matrix (σ × Fin M) (σ × Fin M) ℂ) (A : Finset σ) :
    let W := compress (blockDiag U) (orbitalsOf M A)
    compress ((blockDiag U)ᴴ * X * blockDiag U) (orbitalsOf M A) = Wᴴ * compress X (orbitalsOf M A) * W ∧
      Wᴴ * W = 1 := by
  intro W
  have h := blockDiag_mul_incl (U := U) A
  have h' : (incl (orbitalsOf M A))ᴴ * (blockDiag U)ᴴ = Wᴴ * (incl (orbitalsOf M A))ᴴ := by
    rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_mul]
  constructor
  · rw [compress_eq, compress_eq]
    calc (incl (orbitalsOf M A))ᴴ * ((blockDiag U)ᴴ * X * blockDiag U) * incl (orbitalsOf M A) =
        ((incl (orbitalsOf M A))ᴴ * (blockDiag U)ᴴ) * X * (blockDiag U * incl (orbitalsOf M A)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, h']; simp only [Matrix.mul_assoc, W]
  · calc Wᴴ * W = Wᴴ * ((incl (orbitalsOf M A))ᴴ * incl (orbitalsOf M A)) * W := by
          rw [incl_conjTranspose_mul_incl, Matrix.mul_one]
      _ = ((incl (orbitalsOf M A))ᴴ * (blockDiag U)ᴴ) * (blockDiag U * incl (orbitalsOf M A)) := by
          rw [h, h']; simp only [Matrix.mul_assoc, W]
      _ = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockDiag U)ᴴ, (blockDiag_unitary hU).1, Matrix.one_mul,
            incl_conjTranspose_mul_incl]

/-- The count on a set of whole sites is unchanged by the rotation. -/
lemma tripleCount_conj (hI : QD.CauchyInterlacing.Stmt) (hU : ∀ x, (U x)ᴴ * U x = 1)
    (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (z : ℂ) (b : ℝ) (A : Finset σ) :
    TripleCount z b ((blockDiag U)ᴴ * H * blockDiag U) A ↔ TripleCount z b H A := by
  have hV := blockDiag_unitary hU
  unfold TripleCount
  rw [resolvent_conj hV.1 hV.2, matImPart_conj, (compress_conj hU _ A).1,
    eigCount_conj hI (A := compress (matImPart (matResolvent H z)) (orbitalsOf M A))
      ((isHermitian_matImPart _).submatrix _) (compress_conj hU 0 A).2 rfl]

end Sites

end QD.M5Directions
