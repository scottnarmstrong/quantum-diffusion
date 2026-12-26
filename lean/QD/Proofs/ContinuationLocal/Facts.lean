module

public import QD.Lib.BlockDecay
public import QD.Lib.MatrixBasics
public import QD.Lib.SupDist
public import QD.Lib.MomentForcing
public import QD.Lib.Displacement
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Statements.M7.M7aExpConjClaim

/-!
# Lemma 11.3: the block bounds of Step 3 from the stopping bounds

The block test at order `q_*` in a coordinate attaining `|x - y|_∞` gives
`‖(G_s)_{xy}‖ ≤ 𝖻 (h_d/|x - y|_∞)^{q_*}`; the resolvent norm `‖G_s‖ ≤ R²h²` ((11.9)) and the off-diagonal
bound (8.4) feed the exponential conjugation. Also: entrywise conjugation keeps the bounds of Step 2.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The part of an orbital matrix in the diagonal blocks. -/
lemma sum_siteProj_mul (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ x, siteProj M x * H * siteProj M x = Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0 := by
  ext p q
  simp only [Matrix.sum_apply, siteProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single p.1]
    · simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : p.1 = x
    · have : q.1 ≠ x := fun e => h (hx.trans e.symm)
      simp [this]
    · simp [hx]

/-- The resolvent norm `‖G_s‖ ≤ R² (τ + η)⁻¹` when `Im g ≥ R⁻²` and `S` is stochastic. -/
lemma norm_shifted_le_R {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hu : IsUnit (shiftedArg H S s z g)) {R η : ℝ} (hR : 1 ≤ R) (hz : z.im = η) (hη : 0 ≤ η) (hs : 0 ≤ 1 - s)
    (hpos : 0 < 1 - s + η) (hg : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) :
    ‖shiftedResolvent H S s z g‖ ≤ R ^ 2 * (1 - s + η)⁻¹ := by
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR0 : 0 < R ^ 2 := by linarith
  have hRi : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR2
  have hRi0 : 0 < (R ^ 2)⁻¹ := inv_pos.2 hR0
  have h := QD.Lib.BlockDecay.norm_shifted_le hH S s z g hu (δ := (1 - s + η) * (R ^ 2)⁻¹) (by positivity) ?_
  · rw [mul_inv, inv_inv, mul_comm] at h
    exact h
  intro x
  have hSx : (R ^ 2)⁻¹ ≤ (S *ᵥ fun y => (g y).im) x := by
    have : ∑ y, S x y * (R ^ 2)⁻¹ ≤ ∑ y, S x y * (g y).im :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (hS0 x y)
    rw [← Finset.sum_mul, hS1, one_mul] at this
    exact this
  have h1 := mul_le_mul_of_nonneg_left hSx hs
  have h2 : η * (R ^ 2)⁻¹ ≤ η := mul_le_of_le_one_right hη hRi
  rw [hz]
  nlinarith

/-- A block of `orbDisplaceNorm` is a multiple of the block. -/
lemma block_orbDisplaceNorm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (orbDisplaceNorm γ k G) x y =
      (((γ (multiIndexAbs k))⁻¹ : ℂ) * (displacementMonomial k (x.1 - y.1) : ℂ)) • block G x y := by
  ext a b
  simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The block test at order `q_*` in a coordinate attaining `|x - y|_∞`. -/
lemma block_le_of_test {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ}
    {J η s sIn sFin : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (hT : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qStar Cd further)
    (hd0 : 0 < M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η))
    {G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG' : G' = G ∨ G' = Gᴴ) (x y : Λ) (hxy : 0 < supDist x.1 y.1) :
    ‖block G' x y‖ ≤ M4.bCont J (heightLength (1 - s) η) *
      (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) /
        supDist x.1 y.1) ^ qStar := by
  set hd := M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) with hhd
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    fun i => (x.1 i - y.1 i).natAbs
  have hdi : supDist x.1 y.1 = (x.1 i - y.1 i).natAbs := hi
  have hmem : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hG' with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  have hp : (M3.familyDenominators hd, Pi.single i qStar) ∈
      M4.continuationTested J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) qStar Cd further :=
    Or.inl ⟨rfl, QD.Lib.Moment.multiIndexAbs_single i qStar⟩
  have hb := ((hT G' hmem).2 _ hp).1 x y
  change ‖block (orbDisplaceNorm (M3.familyDenominators hd) (Pi.single i qStar) G') x y‖ ≤ 1 * _ at hb
  rw [block_orbDisplaceNorm, QD.Lib.Moment.multiIndexAbs_single, QD.Lib.displacementMonomial_single, norm_smul, norm_mul, norm_inv,
    one_mul] at hb
  have hD : ‖((((x.1 - y.1) i ^ qStar : ℤ) : ℂ))‖ = (supDist x.1 y.1 : ℝ) ^ qStar := by
    rw [hdi, Complex.norm_intCast, Int.cast_pow, abs_pow]
    simp [Nat.cast_natAbs]
  have hγ : ‖((M3.familyDenominators hd qStar : ℝ) : ℂ)‖ = hd ^ qStar := by
    rw [Complex.norm_real, M3.familyDenominators, Real.norm_of_nonneg (pow_nonneg hd0.le _)]
  rw [hD, hγ] at hb
  have hdpos : (0 : ℝ) < (supDist x.1 y.1 : ℝ) := by exact_mod_cast hxy
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hdpos _)]
  have hq0 : 0 < hd ^ qStar := pow_pos hd0 _
  calc ‖block G' x y‖ * (supDist x.1 y.1 : ℝ) ^ qStar =
        ((hd ^ qStar)⁻¹ * (supDist x.1 y.1 : ℝ) ^ qStar * ‖block G' x y‖) * hd ^ qStar := by field_simp
    _ ≤ M4.bCont J (heightLength (1 - s) η) * hd ^ qStar := mul_le_mul_of_nonneg_right hb hq0.le

/-- The exponential decay of the blocks (`M7aExpConjClaim`) for `G` and `G^*`. -/
lemma block_le_exp (hE : QD.M7aExpConjClaim.Stmt) : ∃ cE : ℝ, 0 < cE ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, IsRangeOne H → ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ),
    IsUnit (shiftedArg H S s z g) → ∀ {b₁ b₂ : ℝ}, 0 ≤ b₁ → 0 < b₂ → M4.OffDiagonalBound b₁ H →
    ‖shiftedResolvent H S s z g‖ ≤ b₂ → ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    (G' = shiftedResolvent H S s z g ∨ G' = (shiftedResolvent H S s z g)ᴴ) → ∀ x y : Λ,
    ‖block G' x y‖ ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y.1) / (1 + b₁ ^ 2 * b₂)) := by
  obtain ⟨cE, hcE, hE'⟩ := hE
  refine ⟨cE, hcE, fun Λ M {H} hH1 S s z g hu b₁ b₂ hb₁ hb₂ hoff hres G' hG' x y => ?_⟩
  have hoff' : ‖H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0‖ ≤ b₁ ^ 2 := by
    have := hoff
    unfold M4.OffDiagonalBound at this
    rw [sum_siteProj_mul] at this
    exact this
  have key := fun x y => QD.Lib.BlockDecay.exp_block_le hE' hH1 S s z g hu (sq_nonneg b₁) hb₂ hoff' hres x y
  rcases hG' with rfl | rfl
  · exact key x y
  · have e : block (shiftedResolvent H S s z g)ᴴ x y = (block (shiftedResolvent H S s z g) y x)ᴴ := by
      ext a b
      simp [block, Matrix.conjTranspose_apply]
    rw [e, Matrix.l2_opNorm_conjTranspose, QD.Lib.SupDist.supDist_comm]
    exact key y x

/-- Entrywise conjugation of a matrix: unit, norm and inverse. -/
lemma conj_bounds {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} {C : ℝ} (hu : IsUnit Z) (hZ : ‖Z‖ ≤ C)
    (hZi : ‖Z⁻¹‖ ≤ C) : IsUnit (Z.map conj) ∧ ‖Z.map conj‖ ≤ C ∧ ‖(Z.map conj)⁻¹‖ ≤ C := by
  have e : ∀ A : Matrix n n ℂ, A.map conj = Aᴴᵀ := fun A => by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hn : ∀ A : Matrix n n ℂ, ‖A.map conj‖ ≤ ‖A‖ := fun A => by
    rw [e]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (Matrix.l2_opNorm_conjTranspose A).le
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).1 hu
  have hu' : IsUnit (Z.map conj) := by
    rw [e, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_conjTranspose]
    exact hdet.star
  refine ⟨hu', (hn Z).trans hZ, ?_⟩
  have hinv : (Z.map conj)⁻¹ = Z⁻¹.map conj := by
    rw [e, e, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]
  rw [hinv]
  exact (hn _).trans hZi

/-- `𝒳(G^*, G^*)` is the entrywise conjugate of `𝒳(G, G)`. -/
lemma twoRes_conjTranspose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Gᴴ Gᴴ = (twoRes G G).map conj := by
  ext x y
  simp only [twoRes, Matrix.map_apply, Matrix.conjTranspose_apply, map_mul, map_sum, map_inv₀, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [RCLike.star_def]
  ring

end QD.ContinuationLocal
