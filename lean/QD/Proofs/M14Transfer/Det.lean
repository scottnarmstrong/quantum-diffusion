module

public import QD.Proofs.M14Transfer.Forms
public import QD.Proofs.M14Transfer.Numeric
public import QD.Defs.M9.Scalar
public import QD.Defs.Setting.Inputs
public import QD.Lib.EntryOpNorm
public import QD.Lib.M8TailShared
public import QD.Lib.MomentKernel
public import QD.Lib.ProfileBounds
public import QD.Lib.RelNorm
public import QD.Lib.ShellSets
public import QD.Lib.SiteFacts
public import QD.Lib.Walk

/-!
# Lemma 19.9: the deterministic part

On one input: the bounds of `ℛ`, `A_{s_J}(E)` and `Y` for the matrices of the cube, from those of Lemma 19.8 at the time
`s_J` on the subcube, the Ward identities, and the smallness of the change of the fixed blocks.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M14Transfer

variable {M : ℕ}

/-! ### The scalar shift -/

lemma shift_facts {A E J : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hJ : 1 ≤ J) :
    √((4 - A ^ 2) / 64) * J ^ (-2 : ℝ) ≤ (scalarShift J E).im ∧ (scalarShift J E).im ≤ 2 * J ^ (-2 : ℝ) ∧
      ‖scalarShift J E - (E : ℂ)‖ ≤ 2 * J ^ (-2 : ℝ) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hη2 : J ^ (-10 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have ht : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
  obtain ⟨-, him, hnorm, -, hlow⟩ := QD.Lib.Moment.mval_facts hE hA hη.le hη1
  rw [QD.Lib.Moment.mval_eq, ite_eq_left hη] at him hnorm hlow
  have hz : (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) = ⟨E, J ^ (-10 : ℝ)⟩ := by
    rw [mul_comm]
    exact (Complex.mk_eq_add_mul_I _ _).symm
  set m := scStieltjes ⟨E, J ^ (-10 : ℝ)⟩ with hm
  have hs : scalarShift J E = (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * m := by
    unfold scalarShift
    rw [hz]
  have hsim : (scalarShift J E).im = J ^ (-10 : ℝ) + J ^ (-2 : ℝ) * m.im := by
    rw [hs, Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.I_mul_im, Complex.ofReal_re,
      Complex.im_ofReal_mul]
  have hc : √((4 - A ^ 2) / 64) ≤ m.im := (Real.sqrt_le_left him.le).2 hlow
  have hm1 : m.im ≤ 1 := (Complex.im_le_norm _).trans hnorm
  refine ⟨?_, ?_, ?_⟩
  · rw [hsim]
    have := mul_le_mul_of_nonneg_left hc ht
    linarith
  · rw [hsim]
    have := mul_le_mul_of_nonneg_left hm1 ht
    linarith
  · have e : scalarShift J E - (E : ℂ) = Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * m := by
      rw [hs]
      ring
    rw [e, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hη.le]
      exact hη2
    · rw [norm_mul, Complex.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht hnorm

/-! ### The fixed support -/

lemma card_box_filter_le (x₀ : Site) (k : ℕ) (p : Site → Prop) [DecidablePred p] :
    ((Finset.Icc (x₀ - fun _ => (k : ℤ)) (x₀ + fun _ => (k : ℤ))).filter p).card ≤ (2 * k + 1) ^ 3 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  have h : ∀ i : Fin 3, (Finset.Icc ((x₀ - fun _ => (k : ℤ) : Site) i) ((x₀ + fun _ => (k : ℤ) : Site) i)).card =
      2 * k + 1 := by
    intro i
    rw [Int.card_Icc, Pi.sub_apply, Pi.add_apply]
    omega
  rw [Pi.card_Icc, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma card_shellBall_le (x₀ : Site) (l : ℕ) : (shellBall x₀ (l + 1)).card ≤ (2 * l + 3) ^ 3 :=
  card_box_filter_le x₀ (l + 1) _

lemma card_ball_le (x₀ : Site) (l : ℕ) : (shellBall x₀ l).card ≤ (2 * l + 3) ^ 3 :=
  (card_box_filter_le x₀ l _).trans (Nat.pow_le_pow_left (by omega) 3)

lemma card_shellSet_le (x₀ : Site) {k l : ℕ} (hk : k ≤ l + 1) : (shellSet x₀ k).card ≤ (2 * l + 3) ^ 3 :=
  (card_box_filter_le x₀ k _).trans (Nat.pow_le_pow_left (by omega) 3)

lemma supDist_le_of_norm1 {x x₀ : Site} {k : ℕ} (h : Site.norm1 (x - x₀) ≤ k) : supDist x x₀ ≤ k := by
  refine Finset.sup_le fun i _ => ?_
  have h1 : |(x - x₀) i| ≤ Site.norm1 (x - x₀) :=
    Finset.single_le_sum (f := fun j => |(x - x₀) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs, Pi.sub_apply] at h1
  omega

lemma shellBall_subset_succ (x₀ : Site) (l : ℕ) : shellBall x₀ l ⊆ shellBall x₀ (l + 1) := by
  intro x hx
  rw [QD.Lib.L1Shells.mem_shellBall] at hx ⊢
  exact hx.trans (by exact_mod_cast l.le_succ)

/-! ### Norms -/

lemma matOpNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖d i‖ ≤ a) : matOpNorm (Matrix.diagonal d) ≤ a := by
  refine QD.Lib.L1Shells.matOpNorm_le_of_vecNorm2 _ ha fun u => ?_
  refine (sq_le_sq₀ (QD.Lib.L1Shells.vecNorm2_nonneg _) (mul_nonneg ha (QD.Lib.L1Shells.vecNorm2_nonneg _))).1 ?_
  rw [mul_pow, QD.Lib.L1Shells.vecNorm2_sq, QD.Lib.L1Shells.vecNorm2_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (sq_nonneg _)

/-- The imaginary part of a matrix with blocks at most `β` has blocks at most `β`. -/
lemma matOpNorm_block_matImPart_le {σ : Type*} [Fintype σ] [DecidableEq σ] (G : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    {β : ℝ} (h : ∀ x y, matOpNorm (block G x y) ≤ β) (x y : σ) : matOpNorm (block (matImPart G) x y) ≤ β := by
  have e : block (matImPart G) x y = (2 * Complex.I)⁻¹ • (block G x y - (block G y x)ᴴ) := by
    ext a b
    rfl
  have h1 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h2 : ‖(block G y x)ᴴ‖ ≤ β := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact h y x
  change ‖block (matImPart G) x y‖ ≤ β
  rw [e, norm_smul, h1]
  have h3 := (norm_sub_le (block G x y) (block G y x)ᴴ).trans (add_le_add (h x y) h2)
  linarith

/-- A block of the matrix between two sets of sites inside the cube has the norm bound of its site blocks. -/
lemma vecNorm2_compress_le {Λ S T : Finset Site} (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hS : S ⊆ Λ) (hT : T ⊆ Λ)
    {β N : ℝ} (hβ : 0 ≤ β) (h : ∀ x y : Λ, matOpNorm (block A x y) ≤ β) (hSN : (S.card : ℝ) ≤ N)
    (hTN : (T.card : ℝ) ≤ N) (u : T × Fin M → ℂ) :
    vecNorm2 (matCompress (cubeToMat A) S T *ᵥ u) ≤ (N ^ 2 * β) * vecNorm2 u := by
  refine (vecNorm2_le_of_blocks _ hβ (fun x y => ?_) u).trans
    (mul_le_mul_of_nonneg_right ?_ (QD.Lib.L1Shells.vecNorm2_nonneg _))
  · have e : (Matrix.of fun o o' => matCompress (cubeToMat A) S T (x, o) (y, o')) =
        block A ⟨x.1, hS x.2⟩ ⟨y.1, hT y.2⟩ := by
      ext o o'
      simp [matCompress, cubeToMat, block, hS x.2, hT y.2]
    rw [e]
    exact h _ _
  · rw [Fintype.card_coe, Fintype.card_coe, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hSN hTN (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hSN)) hβ

lemma matOpNorm_compress_le {Λ S : Finset Site} (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hS : S ⊆ Λ) {β N : ℝ}
    (hβ : 0 ≤ β) (h : ∀ x y : Λ, matOpNorm (block A x y) ≤ β) (hSN : (S.card : ℝ) ≤ N) :
    matOpNorm (matCompress (cubeToMat A) S S) ≤ N ^ 2 * β :=
  QD.Lib.L1Shells.matOpNorm_le_of_vecNorm2 _ (by positivity) fun u => vecNorm2_compress_le A hS hS hβ h hSN hSN u

/-- The compression of a matrix of the cube is a submatrix. -/
lemma compress_eq_submatrix {Λ S : Finset Site} (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hS : S ⊆ Λ) :
    matCompress (cubeToMat A) S S = A.submatrix (fun p : S × Fin M => (⟨p.1.1, hS p.1.2⟩, p.2))
      (fun p => (⟨p.1.1, hS p.1.2⟩, p.2)) := by
  ext a b
  simp [matCompress, cubeToMat, hS a.1.2, hS b.1.2]

/-- The form of a submatrix is the form of the matrix on the vector extended by zero. -/
lemma qf_extend {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix n n ℂ) (e : m → n) (he : Function.Injective e)
    (v : m → ℂ) : qf Z (Function.extend e v (0 : n → ℂ)) = qf (Z.submatrix e e) v := by
  have h0 : ∀ i, i ∉ Set.range e → Function.extend e v (0 : n → ℂ) i = 0 := fun i hi =>
    Function.extend_apply' v (0 : n → ℂ) i fun ⟨a, ha⟩ => hi ⟨a, ha⟩
  have h1 : ∀ i, (Z.submatrix e e *ᵥ v) i = (Z *ᵥ Function.extend e v (0 : n → ℂ)) (e i) := by
    intro i
    refine Fintype.sum_of_injective e he _ _ (fun j hj => by rw [h0 j hj, mul_zero]) fun j => ?_
    rw [he.extend_apply]
    rfl
  unfold qf
  congr 1
  symm
  refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_
  · rw [Pi.star_apply, h0 j hj, star_zero, zero_mul]
  · rw [Pi.star_apply, Pi.star_apply, he.extend_apply, h1]

/-! ### The assembly -/

/-- **The deterministic conclusion of Lemma 19.9** for one input: `H = H^Λ_{s_J}`, `H1 = H^Λ_1`, `H' = H^{Λ'}_{s_J}`. -/
theorem det (hM : 1 ≤ M) {l : ℕ} {x₀ : Site} {Λ Λ' : Finset Site} (hSΛ : shellBall x₀ (l + 1) ⊆ Λ)
    (hSΛ' : shellBall x₀ (l + 1) ⊆ Λ') (H H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (H' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (hH : H.IsHermitian)
    (hco : ∀ a b : Site × Fin M, a.1 ∈ shellBall x₀ (l + 1) → b.1 ∈ shellBall x₀ (l + 1) →
      cubeToMat H' a b = cubeToMat H a b)
    (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {Cpr ν₀ q₀ J E νe ν₅ κ c₀ : ℝ} (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀) (hν₀ : 0 ≤ ν₀) (hνe : 0 ≤ νe) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (hE : |E| ≤ 2) (hMJ : (M : ℝ) ≤ J)
    (hL : Large (((2 * l + 3) ^ 3 : ℕ) : ℝ) νe ν₀ ν₅ κ c₀ J)
    (hy0 : c₀ * J ^ (-2 : ℝ) ≤ (scalarShift J E).im) (hy1 : (scalarShift J E).im ≤ 2 * J ^ (-2 : ℝ))
    (hyE : ‖scalarShift J E - (E : ℂ)‖ ≤ 2 * J ^ (-2 : ℝ))
    -- the blocks at time one and of the increment
    (hb1 : ∀ x y : Λ, matOpNorm (block H1 x y) ≤ J ^ νe)
    (hbd : ∀ x y : Λ, matOpNorm (block (H1 - H) x y) ≤ J ^ νe / J)
    -- the resolvents on the fixed support (Step 1)
    (hcmp : ∀ p r : (shellBall x₀ (l + 1) : Finset Site) × Fin M,
      ‖(H - scalarShift J E • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            (⟨p.1.1, hSΛ p.1.2⟩, p.2) (⟨r.1.1, hSΛ r.1.2⟩, r.2) -
          (H' - scalarShift J E • (1 : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ))⁻¹
            (⟨p.1.1, hSΛ' p.1.2⟩, p.2) (⟨r.1.1, hSΛ' r.1.2⟩, r.2)‖ ≤
        J ^ (-100 : ℝ) / ((((2 * l + 3) ^ 3 : ℕ) : ℝ) * J) ^ 2)
    -- Lemma 19.8 and Lemma 19.7 at time `s_J`
    (hU : IsUnit (ballMatrix (cubeToMat H') x₀ l (E : ℂ)))
    (hinv : matOpNorm (ballMatrix (cubeToMat H') x₀ l (E : ℂ))⁻¹ ≤ J ^ κ)
    (hpsd : ((shellLoad (cubeToMat H') x₀ l)ᴴ *
        matCompress (cubeToMat (matImPart (scalarResolvent J E H'))) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) *
        shellLoad (cubeToMat H') x₀ l - ((J ^ (-κ) : ℝ) : ℂ) • 1).PosSemidef)
    (hball : matOpNorm (matCompress (cubeToMat H') (shellBall x₀ l) (shellBall x₀ l)) ≤ J ^ νe)
    (hsmin : ∀ k ≤ l, J ^ (-ν₅) ≤ leastSingularValue (hoppingBlock H' x₀ k))
    -- the good event at time `s_J`
    (g : Λ → ℂ) (hg : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (hcore : CrudeBoundsCore Cpr q₀ J (J ^ (ν₀ / 2)) H (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g))
    -- the change of the blocks
    (z : ℂ) (hfin : ∀ x y : Λ, matOpNorm (block ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ -
      shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤ 2 * J ^ (-(1 / 4 : ℝ))) :
    let G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g
    let A := ballMatrix (cubeToMat H1) x₀ l (E : ℂ)
    let ℛ := shellLoad (cubeToMat H1) x₀ l
    let Y := matCompress (cubeToMat (matImPart G)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))
    IsUnit A ∧
    (∃ R : ℝ, (∀ u : shellSet x₀ l × Fin M → ℂ, vecNorm2 (ℛ *ᵥ u) ≤ R * vecNorm2 u) ∧
      matOpNorm A + matOpNorm A⁻¹ + R + matOpNorm Y ≤ J ^ (1 / 100 : ℝ)) ∧
    (ℛᴴ * Y * ℛ - ((J ^ (-(1 / 100 : ℝ)) : ℝ) : ℂ) • 1).PosSemidef ∧
    (∀ k ≤ l, J ^ (-ν₅) / 2 ≤ leastSingularValue (hoppingBlock H1 x₀ k)) ∧
    matOpNorm (matCompress (cubeToMat (matImPart ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)))
        (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) - Y) ≤
      2 * (((2 * l + 3) ^ 3 : ℕ) : ℝ) ^ 2 * J ^ (-(1 / 4 : ℝ)) ∧
    IsR1Bounds Cpr ν₀ q₀ J H G := by
  intro G A ℛ Y
  set N : ℝ := (((2 * l + 3) ^ 3 : ℕ) : ℝ) with hN
  have hJ1 : 1 ≤ J := hL.one
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hM0 : 0 < M := hM
  have hβ0 : 0 ≤ J ^ νe := Real.rpow_nonneg hJ0.le _
  have hβ1 : 1 ≤ J ^ νe := Real.one_le_rpow hJ1 hνe
  have hd0 : 0 ≤ J ^ νe / J := div_nonneg hβ0 hJ0.le
  have hdβ : J ^ νe / J ≤ J ^ νe := div_le_self hβ0 hJ1
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow 3 (2 * l + 3) (by omega)
  have hN2 : 2 ≤ N ^ 2 := by
    have : 27 ≤ N := by
      rw [hN]
      exact_mod_cast Nat.pow_le_pow_left (show 3 ≤ 2 * l + 3 by omega) 3
    nlinarith only [this]
  -- the sites
  have hball_sub : shellBall x₀ l ⊆ shellBall x₀ (l + 1) := shellBall_subset_succ x₀ l
  have hNS : ((shellBall x₀ (l + 1)).card : ℝ) ≤ N := Nat.cast_le.2 (card_shellBall_le x₀ l)
  have hNb : ((shellBall x₀ l).card : ℝ) ≤ N := Nat.cast_le.2 (card_ball_le x₀ l)
  have hNk : ∀ k ≤ l + 1, ((shellSet x₀ k).card : ℝ) ≤ N := fun k hk => Nat.cast_le.2 (card_shellSet_le x₀ hk)
  have hkS : ∀ k ≤ l + 1, shellSet x₀ k ⊆ shellBall x₀ (l + 1) := fun k hk => QD.Lib.ShellSets.shellSet_subset_shellBall x₀ hk
  have hentry : ∀ a b : Site × Fin M, a.1 ∈ shellBall x₀ (l + 1) → b.1 ∈ shellBall x₀ (l + 1) →
      cubeToMat H1 a b = cubeToMat H' a b + cubeToMat (H1 - H) a b := by
    intro a b ha hb
    rw [hco a b ha hb]
    simp [cubeToMat, hSΛ ha, hSΛ hb]
  -- the ball matrix
  set Δ := matCompress (cubeToMat (H1 - H)) (shellBall x₀ l) (shellBall x₀ l) with hΔ
  have hΔv : ∀ u, vecNorm2 (Δ *ᵥ u) ≤ (N ^ 2 * (J ^ νe / J)) * vecNorm2 u := fun u =>
    vecNorm2_compress_le (H1 - H) (hball_sub.trans hSΛ) (hball_sub.trans hSΛ) hd0 hbd hNb hNb u
  have hAeq : A = ballMatrix (cubeToMat H') x₀ l (E : ℂ) + Δ := by
    ext a b
    change cubeToMat H1 (a.1.1, a.2) (b.1.1, b.2) - _ - _ =
      (cubeToMat H' (a.1.1, a.2) (b.1.1, b.2) - _ - _) + cubeToMat (H1 - H) (a.1.1, a.2) (b.1.1, b.2)
    rw [hentry (a.1.1, a.2) (b.1.1, b.2) (hball_sub a.1.2) (hball_sub b.1.2)]
    ring
  have hA := isUnit_add_of_small _ Δ hU (Real.rpow_nonneg hJ0.le κ) hinv hΔv hL.inverse
  rw [← hAeq] at hA
  have hAnorm : matOpNorm A ≤ J ^ νe + 4 := by
    set D : shellBall x₀ l × Fin M → ℂ := fun a => (E : ℂ) + Complex.I * (if a.1.1 ∈ shellSet x₀ l then 1 else 0)
      with hD
    have e : A = matCompress (cubeToMat H') (shellBall x₀ l) (shellBall x₀ l) + Δ - Matrix.diagonal D := by
      have eD : Matrix.diagonal D = (E : ℂ) • (1 : Matrix (shellBall x₀ l × Fin M) (shellBall x₀ l × Fin M) ℂ) +
          Complex.I • Matrix.diagonal fun a => if a.1.1 ∈ shellSet x₀ l then 1 else 0 := by
        rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        rfl
      rw [hAeq, eD, ballMatrix]
      abel
    have hDn : matOpNorm (Matrix.diagonal D) ≤ 3 := by
      refine matOpNorm_diagonal_le D (by norm_num) fun a => ?_
      have h1 : ‖Complex.I * (if a.1.1 ∈ shellSet x₀ l then (1 : ℂ) else 0)‖ ≤ 1 := by
        split <;> simp
      have h2 : ‖(E : ℂ)‖ ≤ 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      exact (norm_add_le _ _).trans ((add_le_add h2 h1).trans_eq (by norm_num))
    have hΔn : matOpNorm Δ ≤ 1 :=
      (matOpNorm_compress_le (H1 - H) (hball_sub.trans hSΛ) hd0 hbd hNb).trans hL.small
    rw [e]
    refine (QD.Lib.RelNorm.matOpNorm_sub_le _ _).trans ?_
    have h1 := (QD.Lib.M8TailShared.matOpNorm_add_le' (matCompress (cubeToMat H') (shellBall x₀ l) (shellBall x₀ l)) Δ).trans
      (add_le_add hball hΔn)
    linarith
  -- the loads
  set ℛs := shellLoad (cubeToMat H') x₀ l with hℛs
  have hHblock : ∀ x y : Λ, matOpNorm (block H x y) ≤ 2 * J ^ νe := by
    intro x y
    have e : block H x y = block H1 x y - block (H1 - H) x y := by
      ext a b
      simp [block]
    rw [e, two_mul]
    exact (QD.Lib.RelNorm.matOpNorm_sub_le _ _).trans (add_le_add (hb1 x y) ((hbd x y).trans hdβ))
  have hI : ∀ (a : (shellBall x₀ (l + 1) : Finset Site)) (b : (shellSet x₀ l : Finset Site)),
      a.1 ∈ shellSet x₀ (l + 1) → ¬ a.1 = b.1 := by
    intro a b ha hab
    rw [QD.Lib.L1Shells.mem_shellSet, hab, QD.Lib.L1Shells.mem_shellSet.1 b.2] at ha
    omega
  have hload : ∀ (K : Mat M) (β : ℝ), 0 ≤ β →
      (∀ (a : (shellBall x₀ (l + 1) : Finset Site)) (b : (shellSet x₀ l : Finset Site)), a.1 ∈ shellSet x₀ (l + 1) →
        matOpNorm (Matrix.of fun o o' => K (a.1, o) (b.1, o')) ≤ β) →
      ∀ u, vecNorm2 (shellLoad K x₀ l *ᵥ u) ≤ (N ^ 2 * (1 + β)) * vecNorm2 u := by
    intro K β hβ hK u
    refine (vecNorm2_le_of_blocks _ (show 0 ≤ 1 + β by linarith) (fun a b => ?_) u).trans
      (mul_le_mul_of_nonneg_right ?_ (QD.Lib.L1Shells.vecNorm2_nonneg _))
    · by_cases ha : a.1 ∈ shellSet x₀ (l + 1)
      · have e : (Matrix.of fun o o' => shellLoad K x₀ l (a, o) (b, o')) =
            Matrix.of fun o o' => K (a.1, o) (b.1, o') := by
          ext o o'
          simp [shellLoad, hI a b ha, ha]
        rw [e]
        exact (hK a b ha).trans (le_add_of_nonneg_left zero_le_one)
      · have e : (Matrix.of fun o o' => shellLoad K x₀ l (a, o) (b, o')) =
            Matrix.diagonal fun _ : Fin M => if a.1 = b.1 then Complex.I else 0 := by
          ext o o'
          by_cases h1 : a.1 = b.1
          · by_cases h2 : o = o'
            · simp [shellLoad, h1, h2]
            · have ha' : b.1 ∉ shellSet x₀ (l + 1) := h1 ▸ ha
              simp [shellLoad, h1, h2, ha']
          · simp [shellLoad, h1, ha, Matrix.diagonal_apply]
        rw [e]
        refine (matOpNorm_diagonal_le _ zero_le_one fun _ => ?_).trans (le_add_of_nonneg_right hβ)
        split <;> simp
    · rw [Fintype.card_coe, Fintype.card_coe, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hNS (hNk l l.le_succ) (Nat.cast_nonneg _)
        (zero_le_one.trans hN1)) (by linarith)
  set ρ : ℝ := N ^ 2 * (1 + 2 * J ^ νe) with hρ
  have hsite : ∀ (K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a : (shellBall x₀ (l + 1) : Finset Site))
      (b : (shellSet x₀ l : Finset Site)), (Matrix.of fun o o' => cubeToMat K (a.1, o) (b.1, o')) =
        block K ⟨a.1, hSΛ a.2⟩ ⟨b.1, hSΛ (hkS l l.le_succ b.2)⟩ := by
    intro K a b
    ext o o'
    simp [cubeToMat, block, hSΛ a.2, hSΛ (hkS l l.le_succ b.2)]
  have hℛρ : ∀ u, vecNorm2 (ℛ *ᵥ u) ≤ ρ * vecNorm2 u := by
    refine hload _ _ (by positivity) fun a b _ => ?_
    rw [hsite]
    exact (hb1 _ _).trans (by linarith)
  have hℛsρ : ∀ u, vecNorm2 (ℛs *ᵥ u) ≤ ρ * vecNorm2 u := by
    refine hload _ _ (by positivity) fun a b _ => ?_
    have e : (Matrix.of fun o o' => cubeToMat H' (a.1, o) (b.1, o')) =
        Matrix.of fun o o' => cubeToMat H (a.1, o) (b.1, o') := by
      ext o o'
      exact hco (a.1, o) (b.1, o') a.2 (hkS l l.le_succ b.2)
    rw [e, hsite]
    exact hHblock _ _
  have hΔℛ : ∀ u, vecNorm2 (ℛ *ᵥ u - ℛs *ᵥ u) ≤ (N ^ 2 * (J ^ νe / J)) * vecNorm2 u := by
    intro u
    rw [← Matrix.sub_mulVec]
    refine (vecNorm2_le_of_blocks _ hd0 (fun a b => ?_) u).trans
      (mul_le_mul_of_nonneg_right ?_ (QD.Lib.L1Shells.vecNorm2_nonneg _))
    · by_cases ha : a.1 ∈ shellSet x₀ (l + 1)
      · have e : (Matrix.of fun o o' => (ℛ - ℛs) (a, o) (b, o')) =
            Matrix.of fun o o' => cubeToMat (H1 - H) (a.1, o) (b.1, o') := by
          ext o o'
          have h := hentry (a.1, o) (b.1, o') a.2 (hkS l l.le_succ b.2)
          simp [ℛ, hℛs, shellLoad, hI a b ha, ha, h]
        rw [e, hsite]
        exact hbd _ _
      · have e : (Matrix.of fun o o' => (ℛ - ℛs) (a, o) (b, o')) = 0 := by
          ext o o'
          simp [ℛ, hℛs, shellLoad, ha]
        rw [e, matOpNorm, map_zero, norm_zero]
        exact hd0
    · rw [Fintype.card_coe, Fintype.card_coe, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hNS (hNk l l.le_succ) (Nat.cast_nonneg _)
        (zero_le_one.trans hN1)) hd0
  -- the good input at time `s_J`
  set R : ℝ := J ^ (ν₀ / 2) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJ0 _
  have hR1 : 1 ≤ R := Real.one_le_rpow hJ1 (by linarith)
  have hGblock : ∀ x y : Λ, matOpNorm (block G x y) ≤ R := fun x y =>
    (hcore.2.2 x y).trans (mul_le_of_le_one_right hR0.le
      (QD.Lib.ProfileBounds.profile_le_one hCpr hq₀ hJ0.le _ _))
  have hY : matOpNorm Y ≤ N ^ 2 * R :=
    matOpNorm_compress_le _ hSΛ hR0.le (matOpNorm_block_matImPart_le G hGblock) hNS
  -- the conclusion on `A`, `ℛ`, `Y`
  have h1 : IsUnit A := hA.1
  have h2 : matOpNorm A + matOpNorm A⁻¹ + ρ + matOpNorm Y ≤ J ^ (1 / 100 : ℝ) := by
    refine le_trans ?_ hL.sum
    have hNβ : J ^ νe + 1 ≤ N ^ 2 * J ^ νe := by
      have := mul_le_mul_of_nonneg_right hN2 hβ0
      linarith
    have := hA.2
    linarith
  have hsum : 2 * (N ^ 2 * J ^ (-(1 / 4 : ℝ))) = 2 * N ^ 2 * J ^ (-(1 / 4 : ℝ)) := by ring
  refine ⟨h1, ⟨ρ, hℛρ, h2⟩, ?_, ?_, ?_, hcore⟩
  · -- the lower bound of `ℛ^* Y ℛ`
    set z₀ := scalarShift J E with hz₀
    set y := z₀.im with hy
    have hy00 : 0 < y := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hJ0 _)) hy0
    set S := walkMatrix c Λ with hS
    set t : ℝ := J ^ (-2 : ℝ) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hJ0 _
    have hts : 1 - timeOf J = t := by
      rw [timeOf, sub_sub_cancel]
    have hSnn : ∀ x x', 0 ≤ S x x' := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
    have hg_eq : ∀ x, g x = siteTrace G x := hg.2.1.2
    have him : ∀ x, R⁻¹ ≤ (g x).im := by
      intro x
      rw [hg_eq]
      exact (QD.Lib.SiteFacts.im_siteTrace_bounds hM (block G x x) (hcore.2.1 x).1 (hcore.2.1 x).2).1
    have hgn : ∀ x, ‖g x‖ ≤ R := by
      intro x
      have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM0
      rw [hg_eq, siteTrace, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMr]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => R) fun a _ => ?_).trans_eq ?_)
      · exact (QD.Lib.EntryOpNorm.norm_entry_le (block G x x) a a).trans (hGblock x x)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrow : ∀ x, ∑ x', S x x' = 1 := QD.Lib.Walk.walkMatrix_row_sum
    set δ₁ : ℝ := t * R⁻¹ with hδ₁
    set δ₂ : ℝ := 3 * t * R with hδ₂
    have hδ₁0 : 0 < δ₁ := mul_pos ht0 (inv_pos.2 hR0)
    have hd : ∀ x, δ₁ ≤ (1 - timeOf J) * (S *ᵥ fun x' => (g x').im) x := by
      intro x
      rw [hts, hδ₁]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      calc R⁻¹ = ∑ x', S x x' * R⁻¹ := by rw [← Finset.sum_mul, hrow, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (him x') (hSnn x x')
    have hSg : ∀ x, ‖(cplx S *ᵥ g) x‖ ≤ R := by
      intro x
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun x' => S x x' * R) fun x' _ => ?_).trans_eq ?_)
      · change ‖((S x x' : ℝ) : ℂ) * g x'‖ ≤ _
        rw [norm_mul, Complex.norm_of_nonneg (hSnn x x')]
        exact mul_le_mul_of_nonneg_left (hgn x') (hSnn x x')
      · rw [← Finset.sum_mul, hrow, one_mul]
    have hdiff : matOpNorm (shiftedArg H S (timeOf J) E g - (H - z₀ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))) ≤ δ₂ := by
      have e : shiftedArg H S (timeOf J) E g - (H - z₀ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) =
          Matrix.diagonal fun p : Λ × Fin M => (z₀ - E) - (t : ℂ) * (cplx S *ᵥ g) p.1 := by
        rw [shiftedArg, hts, orbDiag, ← Matrix.diagonal_sub, ← Matrix.smul_one_eq_diagonal]
        have e2 : (Matrix.diagonal fun p : Λ × Fin M => (t : ℂ) * (cplx S *ᵥ g) p.1) =
            (t : ℂ) • Matrix.diagonal fun p : Λ × Fin M => (cplx S *ᵥ g) p.1 := by
          rw [← Matrix.diagonal_smul]
          rfl
        rw [e2, sub_smul]
        abel
      rw [e]
      refine matOpNorm_diagonal_le _ (by positivity) fun p => ?_
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_of_nonneg ht0.le]
      have h3 := mul_le_mul_of_nonneg_left (hSg p.1) ht0.le
      have h4 := mul_le_mul_of_nonneg_left hR1 ht0.le
      rw [hδ₂]
      linarith
    set K : ℝ := 32 / c₀ ^ 2 * J ^ (3 * ν₀ / 2) with hK
    have hK0 : 0 < K := mul_pos (by positivity) (Real.rpow_pos_of_pos hJ0 _)
    have hfac : y * (1 + δ₂ / y) ^ 2 ≤ δ₁ * K := by
      have hcR : 1 ≤ R / c₀ := (one_le_div hc₀).2 (hc₀1.trans hR1)
      have h3 : δ₂ / y ≤ 3 * (R / c₀) := by
        rw [div_le_iff₀ hy00, hδ₂]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy0 (by positivity))
        field_simp
      have h4 : 1 + δ₂ / y ≤ 4 * (R / c₀) := by linarith
      have h5 : 0 ≤ 1 + δ₂ / y := add_nonneg zero_le_one (div_nonneg (by positivity) hy00.le)
      refine (mul_le_mul hy1 (pow_le_pow_left₀ h5 h4 2) (sq_nonneg _) (by positivity)).trans_eq ?_
      have e3 : J ^ (3 * ν₀ / 2) = R ^ 3 := by
        rw [hR, ← Real.rpow_mul_natCast hJ0.le]
        congr 1
        push_cast
        ring
      rw [hδ₁, hK, e3]
      field_simp
      ring
    have hY0h : (matCompress (cubeToMat (matImPart (scalarResolvent J E H'))) (shellBall x₀ (l + 1))
        (shellBall x₀ (l + 1))).IsHermitian := by
      rw [compress_eq_submatrix _ hSΛ']
      exact (QD.Lib.ImaginaryTools.isHermitian_matImPart _).submatrix _
    have hYh : Y.IsHermitian := by
      change (matCompress (cubeToMat (matImPart G)) _ _).IsHermitian
      rw [compress_eq_submatrix _ hSΛ]
      exact (QD.Lib.ImaginaryTools.isHermitian_matImPart _).submatrix _
    rw [posSemidef_conj_sub_iff Y hYh]
    intro w
    have h0 := (posSemidef_conj_sub_iff _ hY0h _ _).1 hpsd w
    set v := ℛs *ᵥ w with hv
    set Y0 := matCompress (cubeToMat (matImPart (scalarResolvent J E H'))) (shellBall x₀ (l + 1))
      (shellBall x₀ (l + 1)) with hY0
    set Y1 := matCompress (cubeToMat (matImPart (H - z₀ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹))
      (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) with hY1
    have hw0 := QD.Lib.L1Shells.vecNorm2_nonneg w
    have hv0 : vecNorm2 v ≤ ρ * vecNorm2 w := hℛsρ w
    -- Step 1: replace the subcube by the cube
    have hY01 : matOpNorm (Y1 - Y0) ≤ J ^ (-100 : ℝ) := by
      set ε : ℝ := J ^ (-100 : ℝ) / (N * J) ^ 2 with hε
      have hε0 : 0 ≤ ε := div_nonneg (Real.rpow_nonneg hJ0.le _) (sq_nonneg _)
      have hcard : (Fintype.card ((shellBall x₀ (l + 1) : Finset Site) × Fin M) : ℝ) ≤ N * J := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
        exact mul_le_mul hNS hMJ (Nat.cast_nonneg _) (zero_le_one.trans hN1)
      refine (matOpNorm_le_of_entries _ hε0 fun p r => ?_).trans
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hε0).trans_eq ?_)
      · rw [hY1, hY0, compress_eq_submatrix _ hSΛ, compress_eq_submatrix _ hSΛ']
        have h3 := hcmp p r
        have h4 := hcmp r p
        rw [← norm_star] at h4
        simp only [Matrix.sub_apply, Matrix.submatrix_apply, matImPart, Matrix.smul_apply, Matrix.conjTranspose_apply,
          scalarResolvent, matResolvent, smul_eq_mul]
        rw [← mul_sub, norm_mul]
        have h5 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by
          rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
        rw [h5]
        rw [star_sub] at h4
        refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ ε + ε) (by norm_num)) (by linarith)
        refine le_trans (le_of_eq (congrArg norm (sub_sub_sub_comm _ _ _ _))) ?_
        exact (norm_sub_le _ _).trans (add_le_add h3 h4)
      · rw [hε, mul_div_cancel₀]
        exact pow_ne_zero _ (mul_ne_zero (zero_lt_one.trans_le hN1).ne' hJ0.ne')
    have hq1 : J ^ (-κ) / 2 * vecNorm2 w ^ 2 ≤ qf Y1 v := by
      have h3 := qf_add_ge (Y1 - Y0) (y := J ^ (-100 : ℝ)) (a := 0) (e := ρ * vecNorm2 w) hY01 0 v
        (by rw [QD.Lib.L1Shells.vecNorm2_eq_norm, WithLp.toLp_zero, norm_zero]) hv0
      have h4 : qf (Y1 - Y0) 0 = 0 := by simp [qf]
      have h5 : qf (Y1 - Y0) v = qf Y1 v - qf Y0 v := by
        unfold qf
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      rw [zero_add, h4, h5, mul_zero, zero_add, zero_sub] at h3
      have h6 := mul_le_mul_of_nonneg_right hL.first (sq_nonneg (vecNorm2 w))
      rw [← hρ] at h6
      linear_combination h0 + h3 + h6
    -- Step 2: the Ward identities
    have hq2 : J ^ (-κ) / (2 * K) * vecNorm2 w ^ 2 ≤ qf Y v := by
      set ι : (shellBall x₀ (l + 1) : Finset Site) × Fin M → Λ × Fin M := fun p => (⟨p.1.1, hSΛ p.1.2⟩, p.2) with hι
      have hιi : Function.Injective ι := by
        intro a b hab
        have h3 := Prod.ext_iff.1 hab
        exact Prod.ext (Subtype.ext (congrArg Subtype.val h3.1 :)) h3.2
      have hcmpq := form_compare hH S (timeOf J) E g hg.2.1.1 z₀ hy00 hδ₁0 hd hdiff (Function.extend ι v 0)
      rw [qf_extend _ ι hιi, qf_extend _ ι hιi, ← compress_eq_submatrix _ hSΛ,
        ← compress_eq_submatrix _ hSΛ] at hcmpq
      change δ₁ * qf Y1 v ≤ y * (1 + δ₂ / y) ^ 2 * qf Y v at hcmpq
      have h3 : 0 ≤ J ^ (-κ) / 2 * vecNorm2 w ^ 2 :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg hJ0.le _) two_pos.le) (sq_nonneg _)
      have h4 : 0 ≤ y * (1 + δ₂ / y) ^ 2 * qf Y v := (mul_nonneg hδ₁0.le (h3.trans hq1)).trans hcmpq
      have h5 : 0 < y * (1 + δ₂ / y) ^ 2 :=
        mul_pos hy00 (pow_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) hy00.le)) 2)
      have h6 : 0 ≤ qf Y v := nonneg_of_mul_nonneg_right h4 h5
      have h7 : qf Y1 v ≤ K * qf Y v := by
        refine le_of_mul_le_mul_left ?_ hδ₁0
        rw [← mul_assoc]
        exact hcmpq.trans (mul_le_mul_of_nonneg_right hfac h6)
      have e : J ^ (-κ) / (2 * K) * vecNorm2 w ^ 2 = (J ^ (-κ) / 2 * vecNorm2 w ^ 2) / K := by
        field_simp
      rw [e, div_le_iff₀ hK0, mul_comm (qf Y v)]
      exact hq1.trans h7
    -- the load at time one
    have e : ℛ *ᵥ w = v + (ℛ *ᵥ w - ℛs *ᵥ w) := by rw [hv, add_sub_cancel]
    set d : ℝ := N ^ 2 * (J ^ νe / J) with hdd
    have hdn : 0 ≤ d := mul_nonneg (sq_nonneg _) hd0
    have h3 := qf_add_ge Y (y := N ^ 2 * R) (a := ρ * vecNorm2 w) (e := d * vecNorm2 w) hY v
      (ℛ *ᵥ w - ℛs *ᵥ w) hv0 (hΔℛ w)
    rw [← e] at h3
    refine le_trans ?_ h3
    have hdρ : d ≤ ρ := by
      refine hL.small.trans ?_
      rw [hρ]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 2 * J ^ νe by linarith) (sq_nonneg N)
      linarith
    have h4 : N ^ 2 * R * (d * vecNorm2 w) * (2 * (ρ * vecNorm2 w) + d * vecNorm2 w) ≤
        N ^ 2 * R * (3 * ρ * d) * vecNorm2 w ^ 2 := by
      have h5 : N ^ 2 * R * (d * vecNorm2 w) * (d * vecNorm2 w) ≤
          N ^ 2 * R * (d * vecNorm2 w) * (ρ * vecNorm2 w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdρ hw0)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hR0.le) (mul_nonneg hdn hw0))
      linear_combination h5
    have h6 := mul_le_mul_of_nonneg_right hL.lower (sq_nonneg (vecNorm2 w))
    rw [← hK, ← hR, ← hρ, ← hdd] at h6
    linear_combination h6 + hq2 + h4
  · -- the least singular values
    intro k hk
    have : Nonempty (↥(shellSet x₀ k) × Fin M) := by
      obtain ⟨x, hx⟩ := QD.Lib.ShellSets.shellSet_nonempty x₀ k
      exact ⟨(⟨x, hx⟩, ⟨0, hM0⟩)⟩
    have e : hoppingBlock H1 x₀ k = hoppingBlock H' x₀ k +
        matCompress (cubeToMat (H1 - H)) (shellSet x₀ (k + 1)) (shellSet x₀ k) := by
      ext a b
      exact hentry (a.1.1, a.2) (b.1.1, b.2) (hkS (k + 1) (by omega) a.1.2) (hkS k (by omega) b.1.2)
    have h3 := leastSingularValue_add _ (matCompress (cubeToMat (H1 - H)) (shellSet x₀ (k + 1)) (shellSet x₀ k))
      (hsmin k hk) (d := N ^ 2 * (J ^ νe / J)) fun u => vecNorm2_compress_le (H1 - H)
        ((hkS (k + 1) (by omega)).trans hSΛ) ((hkS k (by omega)).trans hSΛ) hd0 hbd (hNk _ (by omega))
        (hNk _ (by omega)) u
    rw [← e] at h3
    have h4 := hL.singular
    linarith
  · -- the resolvent at the upper parameter
    have e : matCompress (cubeToMat (matImPart ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)))
        (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) - Y =
        matCompress (cubeToMat (matImPart ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ - G)))
          (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) := by
      change _ - matCompress (cubeToMat (matImPart G)) _ _ = _
      rw [compress_eq_submatrix _ hSΛ, compress_eq_submatrix _ hSΛ, compress_eq_submatrix _ hSΛ]
      ext a b
      simp only [matImPart, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, star_sub]
      ring
    have h2q : 0 ≤ 2 * J ^ (-(1 / 4 : ℝ)) := mul_nonneg two_pos.le (Real.rpow_nonneg hJ0.le _)
    rw [e]
    refine (matOpNorm_compress_le _ hSΛ h2q (matOpNorm_block_matImPart_le _ hfin) hNS).trans_eq ?_
    ring

end QD.M14Transfer
