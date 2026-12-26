module

public import QD.Statements.M7.M7aExpConjClaim
public import QD.Proofs.M9Transport.Embed
public import QD.Lib.BlockDecay
public import QD.Lib.SchurComplement

/-!
# Lemma 14.8, Step 2: changing the cube changes the inverse on `Q` very little

proof of Lemma 14.8: "Compare with the direct sum of the smaller Hamiltonian and the exterior restriction. The
difference is supported on the joining bonds and the altered diagonal blocks. Exponential conjugation `T^{-1}GT` of the smaller
inverse `G` … gives an error bounded by a fixed power of `ℓ` times `exp(-cℓ^{98}/(1+√Θ))` in the resolvent identity, using only
the bound `ℓ²` for the larger inverse."

With `ι` the inclusion of the orbitals of `Λ_s ⊆ Λ_b`, `G_s, G_b` the two resolvents and `D = ι H_s ιᴴ - H_b ι ιᴴ`, the
resolvent identity reads `P_Q(G_b - ι G_s ιᴴ)P_Q = P_Q G_b D ι G_s ιᴴ P_Q`. The columns of `D` vanish off the sites `F` next to
the new part of the cube, and the blocks `(G_s)_{vy}`, `v ∈ F`, `y ∈ Q`, decay exponentially (`M7aExpConjClaim`, applied at
each
`y`; the decay from the set `Q` is not needed).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ} {Λ Λs Λb : Finset (Fin 3 → ℤ)}

lemma block_mul (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (A * B) x y = ∑ v, block A x v * block B v y := by
  ext a b
  simp only [block, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

lemma norm_block_mul_le (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block (A * B) x y‖ ≤ ∑ v, ‖block A x v‖ * ‖block B v y‖ := by
  rw [block_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => Matrix.l2_opNorm_mul _ _)

/-- The norm of an orbital matrix is at most twice the sum of the norms of its blocks. -/
lemma norm_le_sum_blocks (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖A‖ ≤ 2 * ∑ x, ∑ y, ‖block A x y‖ := by
  set T := ∑ x, ∑ y, ‖block A x y‖ with hT
  have hle : ∀ x y, ‖block A x y‖ ≤ T := fun x y =>
    (Finset.single_le_sum (f := fun y => ‖block A x y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, ‖block A x y‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ x))
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine QD.Lib.BlockSchur.norm_le_of_block_le A (fun x y => ‖block A x y‖ + ‖block A y x‖) (2 * T) (by positivity)
    (fun x y => by positivity) (fun x y => add_comm _ _) (fun x => ?_) (fun x y => le_add_of_nonneg_right (norm_nonneg _))
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add (Finset.single_le_sum (f := fun x => ∑ y, ‖block A x y‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ x)) ?_
  rw [hT, Finset.sum_comm]
  exact Finset.single_le_sum (f := fun y => ∑ x, ‖block A x y‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ x)

lemma orbProjSet_mul_self (Q : Finset (Fin 3 → ℤ)) : orbProjSet (Λ := Λ) M Q * orbProjSet M Q = orbProjSet M Q := by
  rw [orbProjSet, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

lemma norm_orbProjSet_le (Q : Finset (Fin 3 → ℤ)) : ‖orbProjSet (Λ := Λ) M Q‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (orbProjSet (Λ := Λ) M Q)
  rw [orbProjSet_conjTranspose, orbProjSet_mul_self] at e
  have h0 := norm_nonneg (orbProjSet (Λ := Λ) M Q)
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    exact zero_le_one
  · nlinarith

/-- The resolvent of a Hermitian matrix has norm at most `(Im z)⁻¹`. -/
lemma norm_matResolvent_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖matResolvent H z‖ ≤ z.im⁻¹ := by
  refine QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ (QD.Lib.SchurComplement.isUnit_sub_smul hH hz) hz fun v => ?_
  have h1 := hH.im_star_dotProduct_mulVec_self v
  have hvv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  have h2 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by simpa using h1
  rw [h2]
  linarith

/-- `M7aExpConjClaim` for the resolvent of a Hermitian range-one matrix of norm at most `a`. -/
lemma block_resolvent_decay (hE : QD.M7aExpConjClaim.Stmt) :
    ∃ cE : ℝ, 0 < cE ∧ ∀ {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {a : ℝ},
      H.IsHermitian → IsRangeOne H → 0 < z.im → 0 ≤ a → ‖H‖ ≤ a → ∀ x y : Λ,
        ‖block (matResolvent H z) x y‖ ≤ 2 * z.im⁻¹ * Real.exp (-(cE * supDist x.1 y.1) / (1 + 2 * a * z.im⁻¹)) := by
  obtain ⟨cE, hcE, hE'⟩ := hE
  refine ⟨cE, hcE, fun {M Λ H z a} hH hR hz ha hHa x y => ?_⟩
  set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hZ
  have hu : IsUnit Z := QD.Lib.SchurComplement.isUnit_sub_smul hH hz
  have hZR : IsRangeOne Z := by
    intro u w huw hnn
    have h0 := hR u w huw hnn
    ext a' b'
    have hne : (u, a') ≠ (w, b') := fun e => huw (congrArg Prod.fst e)
    have := congrFun (congrFun h0 a') b'
    simp only [block, Matrix.zero_apply] at this ⊢
    simp [hZ, hne, this]
  have hoff : matOpNorm (Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0) ≤ 2 * a := by
    have e : (Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0) =
        H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0 := by
      ext p q
      by_cases h : p.1 = q.1
      · simp [h]
      · have hne : p ≠ q := fun e => h (congrArg Prod.fst e)
        simp [h, hZ, Matrix.one_apply, hne]
    change ‖_‖ ≤ _
    rw [e, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hHa (QD.Lib.BlockDecay.norm_blockDiagonal_le H ha hHa))
  have hinv : matOpNorm Z⁻¹ ≤ z.im⁻¹ := norm_matResolvent_le hH hz
  exact ((hE' Λ M Z (2 * a) z.im⁻¹ hu hZR (by positivity) (inv_pos.2 hz) hoff hinv y).2 x).1

/-- The resolvent identity of Step 2 (proof of Lemma 14.8), as an identity of matrices on `Λ_b`. -/
lemma compare_identity (h : Λs ⊆ Λb) {Hs : Matrix (Λs × Fin M) (Λs × Fin M) ℂ}
    {Hb : Matrix (Λb × Fin M) (Λb × Fin M) ℂ} (hHs : Hs.IsHermitian) (hHb : Hb.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λs) :
    orbProjSet M Q * (matResolvent Hb z - push h (matResolvent Hs z)) * orbProjSet M Q =
      orbProjSet M Q * matResolvent Hb z * ((push h Hs - Hb * push h 1) * (push h (matResolvent Hs z) * orbProjSet M Q)) := by
  set gs := matResolvent Hs z with hgs
  set Gb := matResolvent Hb z with hGb
  have hus : IsUnit (Hs - z • (1 : Matrix (Λs × Fin M) (Λs × Fin M) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hHs hz)
  have hub : IsUnit (Hb - z • (1 : Matrix (Λb × Fin M) (Λb × Fin M) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hHb hz)
  have e1 : Hs * gs = 1 + z • gs := by
    have := Matrix.mul_nonsing_inv _ hus
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at this
    exact sub_eq_iff_eq_add.1 this
  have e2 : Gb * Hb = 1 + z • Gb := by
    have := Matrix.nonsing_inv_mul _ hub
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
    exact sub_eq_iff_eq_add.1 this
  have hPQ : orbProjSet (Λ := Λb) M Q = push h (orbProjSet M Q) := orbProjSet_eq_push h hQ
  have e3 : push h 1 * orbProjSet (Λ := Λb) M Q = orbProjSet M Q := by
    rw [hPQ, push_mul, Matrix.one_mul]
  have e4 : push h 1 * push h gs = push h gs := by rw [push_mul, Matrix.one_mul]
  have key : Gb * (push h Hs - Hb * push h 1) * push h gs = Gb * push h 1 - push h gs := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Gb (push h Hs), push_mul, e1, push_add, push_smul,
      ← Matrix.mul_assoc Gb Hb, e2, Matrix.mul_assoc _ (push h 1), e4, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul]
    abel
  calc orbProjSet M Q * (Gb - push h gs) * orbProjSet M Q
      = orbProjSet M Q * ((Gb * (push h Hs - Hb * push h 1) * push h gs) * orbProjSet M Q) := by
        rw [key, Matrix.sub_mul, Matrix.mul_assoc Gb, e3, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end QD.M9Transport
