module

public import QD.Statements.M2.M2Interp
public import QD.Statements.M2.M2Inverses
public import QD.Statements.M4.Ward
public import QD.Statements.M3.M3HdruleClaim
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Statements.M4.M4FamiliesClaim
public import QD.Statements.M4.M4RankClaim
public import QD.Statements.M4.Operator
public import QD.Statements.Background.SchattenInequalities
public import QD.Lib.Walk
public import QD.Lib.WardIdentity
public import QD.Lib.MatrixNorms
public import QD.Lib.BlockNorm
public import QD.Lib.DoublingScales
public import QD.Proofs.Operator.Norms

/-!
# Lemma 8.15: weighted displaced matrices

Proof.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Operator

open QD.M3 QD.M4 QD.Lib.DoublingScales

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Displacement and diagonal factors -/

lemma orbDisplace_diagonal (a b : Λ × Fin M → ℂ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplace k (Matrix.diagonal a * Z * Matrix.diagonal b) =
      Matrix.diagonal a * orbDisplace k Z * Matrix.diagonal b := by
  ext i j
  simp only [orbDisplace, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

lemma orbDisplace_zero (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : orbDisplace 0 Z = Z := by
  ext i j
  simp [orbDisplace, displacementMonomial]

lemma weightedDisplaced_eq (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    weightedDisplaced S g₀ γ k G = ((γ (multiIndexAbs k) : ℂ))⁻¹ •
      orbDisplace k (orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ)) * G *
        orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ))) := by
  rw [weightedDisplaced, orbDisplaceNorm]
  simp only [orbDiag]
  rw [orbDisplace_diagonal, Matrix.mul_smul, Matrix.smul_mul]

lemma orbProjSet_self : orbProjSet (Λ := Λ) M Λ = 1 := by
  rw [orbProjSet, ← Matrix.diagonal_one]
  congr 1
  funext p
  exact ite_eq_left p.1.2

/-! ### Schatten norms -/

lemma schatten_smul_le (hSch : QD.SchattenInequalities.Stmt) {p : ℝ} (hp : 1 ≤ p) (c : ℂ)
    (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : schattenNorm p (c • Z) ≤ ‖c‖ * schattenNorm p Z := by
  have h := (hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.1 p hp (c • 1) Z
  rw [Matrix.smul_mul, Matrix.one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h1 : (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = proj fun _ => True := by
      simp [proj]
    rw [h1]
    exact norm_proj_le _
  · exact (norm_nonneg _).trans ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp Z)

/-- `‖P_{Λ'}‖_p ≤ (M|Λ'|)^{1/p}`. -/
lemma schatten_orbProjSet_le (Λ' : Finset (Fin 3 → ℤ)) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (orbProjSet (Λ := Λ) M Λ') ≤ ((M : ℝ) * Λ'.card) ^ (1 / p) := by
  have h : orbProjSet (Λ := Λ) M Λ' =
      Matrix.diagonal fun i : Λ × Fin M => if i.1.1 ∈ Λ' then (1 : ℂ) else 0 := rfl
  rw [h, schattenNorm_indicator _ hp]
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
  have hc : (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ').card ≤ Λ'.card * M := by
    have h2 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ')
      (t := Λ' ×ˢ (Finset.univ : Finset (Fin M))) (fun i => (i.1.1, i.2))
      (fun i hi => Finset.mem_product.2 ⟨(Finset.mem_filter.1 hi).2, Finset.mem_univ _⟩)
      (fun i _ j _ hij => Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (congrArg Prod.snd hij :))
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  rw [mul_comm]
  exact_mod_cast hc

/-- Interpolation between the order zero and the pure tested orders (proof of Lemma 8.15). -/
lemma schatten_orders (hSch : QD.SchattenInequalities.Stmt) {q : ℕ} (hq : 1 ≤ q) {C : ℝ}
    (hI : ∀ p : ℝ, 1 ≤ p → ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < q →
      ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      schattenNorm p (orbDisplace k Z) ≤ C * schattenNorm p Z ^ (1 - (multiIndexAbs k : ℝ) / q) *
        (max (max (schattenNorm p (orbDisplace (Pi.single 0 q) Z)) (schattenNorm p (orbDisplace (Pi.single 1 q) Z)))
          (schattenNorm p (orbDisplace (Pi.single 2 q) Z))) ^ ((multiIndexAbs k : ℝ) / q))
    (hC : 1 ≤ C) {p : ℝ} (hp : 1 ≤ p) {f h γ₁ : ℝ} (hf : 1 ≤ f) (hγ : 1 ≤ γ₁) (γ : ℕ → ℝ)
    (hγj : ∀ j ≤ q, γ j = γ₁ ^ j) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h0 : schattenNorm p Z ≤ f ^ (1 / 10 : ℝ) * h ^ 2)
    (htest : ∀ k : Fin 3 → ℕ, multiIndexAbs k = q →
      schattenNorm p (((γ (multiIndexAbs k) : ℂ))⁻¹ • orbDisplace k Z) ≤ f * h ^ 2)
    (k : Fin 3 → ℕ) (hk : multiIndexAbs k ≤ q) :
    schattenNorm p (((γ (multiIndexAbs k) : ℂ))⁻¹ • orbDisplace k Z) ≤
      C * f ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / q) * h ^ 2 := by
  have hf0 : 0 < f := by linarith
  have hγ0 : 0 < γ₁ := by linarith
  have hnn : ∀ W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, 0 ≤ schattenNorm p W := fun W =>
    (norm_nonneg _).trans ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp W)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmono : ∀ e : ℝ, 0 ≤ f ^ e * h ^ 2 := fun e => mul_nonneg (Real.rpow_nonneg hf0.le _) (sq_nonneg _)
  have hC0 : ∀ e : ℝ, f ^ e * h ^ 2 ≤ C * f ^ e * h ^ 2 := fun e => by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (hmono e) hC
  rcases Nat.eq_zero_or_pos (multiIndexAbs k) with hk0 | hkpos
  · have hk' : k = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.1 hk0 i (Finset.mem_univ i)
    rw [hk0, hγj 0 (Nat.zero_le _), hk', orbDisplace_zero]
    simp only [pow_zero, Complex.ofReal_one, inv_one, one_smul, Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact h0.trans (hC0 _)
  rcases hk.eq_or_lt with hkq | hkq
  · have e1 : (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / q) = 1 := by
      rw [hkq]
      field_simp
      ring
    rw [e1]
    refine (htest k hkq).trans ?_
    have := hC0 1
    rw [Real.rpow_one] at this ⊢
    exact this
  set θ : ℝ := (multiIndexAbs k : ℝ) / q with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one hq0).2 (by exact_mod_cast hk)
    linarith
  set A := γ₁ ^ q * (f * h ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpure : ∀ i : Fin 3, schattenNorm p (orbDisplace (Pi.single i q) Z) ≤ A := by
    intro i
    have habs : multiIndexAbs (Pi.single i q) = q := by
      simp [multiIndexAbs, Finset.sum_pi_single']
    have h1 := htest _ habs
    rw [habs, hγj q le_rfl] at h1
    have hne : ((γ₁ ^ q : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hγ0 q).ne'
    have h2 := schatten_smul_le hSch hp ((γ₁ ^ q : ℝ) : ℂ)
      ((((γ₁ ^ q : ℝ) : ℂ))⁻¹ • orbDisplace (Pi.single i q) Z)
    rw [smul_inv_smul₀ hne, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hγ0.le q)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0.le q))
  have h1 := hI p hp k hkpos hkq Z
  have h2 : schattenNorm p (orbDisplace k Z) ≤ C * (f ^ (1 / 10 : ℝ) * h ^ 2) ^ (1 - θ) * A ^ θ := by
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hnn _) h0 hθ1) (by linarith))
      (Real.rpow_le_rpow (le_max_of_le_right (hnn _)) (max_le (max_le (hpure 0) (hpure 1)) (hpure 2)) hθ0)
      (Real.rpow_nonneg (le_max_of_le_right (hnn _)) _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (hmono _) _)))
  have e3 : A ^ θ = γ₁ ^ multiIndexAbs k * (f * h ^ 2) ^ θ := by
    rw [hA, Real.mul_rpow (pow_nonneg hγ0.le _) (by positivity), ← Real.rpow_natCast γ₁ q,
      ← Real.rpow_mul hγ0.le, hθ, mul_div_cancel₀ _ hq0.ne', Real.rpow_natCast]
  have e4 : (f ^ (1 / 10 : ℝ) * h ^ 2) ^ (1 - θ) * (f * h ^ 2) ^ θ =
      f ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / q) * h ^ 2 := by
    have hh2 : (h ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ = h ^ 2 := by
      rw [← Real.rpow_add_of_nonneg (sq_nonneg h) hθ1 hθ0, sub_add_cancel, Real.rpow_one]
    have hff : (f ^ (1 / 10 : ℝ)) ^ (1 - θ) * f ^ θ = f ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / q) := by
      rw [← Real.rpow_mul hf0.le, ← Real.rpow_add hf0]
      congr 1
      rw [hθ]
      ring
    rw [Real.mul_rpow (Real.rpow_nonneg hf0.le _) (sq_nonneg h), Real.mul_rpow hf0.le (sq_nonneg h)]
    calc _ = ((f ^ (1 / 10 : ℝ)) ^ (1 - θ) * f ^ θ) * ((h ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ) := by ring
      _ = _ := by rw [hff, hh2]
  have hγk : 0 < γ₁ ^ multiIndexAbs k := pow_pos hγ0 _
  rw [hγj _ hk]
  refine (schatten_smul_le hSch hp _ _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hγk.le, inv_mul_le_iff₀ hγk]
  refine h2.trans (le_of_eq ?_)
  rw [e3, mul_assoc C (f ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / q)), ← e4]
  ring

/-! ### Near and far blocks -/

/-- The near part and Schur's test over the boxes of side `ℓ` (proof of Lemma 8.15). -/
lemma opNorm_of_boxes {a : Fin 3 → ℤ} {n ℓ : ℕ} (hΛ : Λ = cube a n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {r : ℝ}
    (hr : r < ℓ) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {e ε B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hfar : ∀ i j : Λ × Fin M, r < supDist i.1.1 j.1.1 → ‖Φ i j‖ ≤ e)
    (hcard : (Fintype.card (Λ × Fin M) : ℝ) * e ≤ ε)
    (hbox : ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → box lo hi ⊆ Λ → (∀ i, boxSide lo hi i = (ℓ : ℤ)) →
      ‖orbProjSet M (box lo hi) * Φ‖ ≤ B) : ‖Φ‖ ≤ 27 * (B + ε) + ε := by
  set Far : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    Matrix.of fun i j => if r < supDist i.1.1 j.1.1 then Φ i j else 0 with hFar
  set Z := Φ - Far with hZ
  have hFarn : ‖Far‖ ≤ ε := by
    refine le_trans ?_ hcard
    refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg _) he)
    refine (QD.Lib.MatrixNorms.norm_sq_le_sum Far).trans ?_
    have h1 : ∀ i j, ‖Far i j‖ ^ 2 ≤ e ^ 2 := by
      intro i j
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [hFar, Matrix.of_apply]
      split_ifs with h
      · exact hfar i j h
      · simpa using he
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans hFarn
  set lab : Λ × Fin M → (Fin 3 → ℤ) := fun p i => (p.1.1 i - (a i + 1)) / (ℓ : ℤ) with hlab
  have hcoord : ∀ x : Λ, ∀ i, a i + 1 ≤ x.1 i ∧ x.1 i ≤ a i + n := by
    intro x i
    have h := (Finset.ext_iff.1 hΛ x.1).1 x.2
    rw [cube, box, Finset.mem_Icc] at h
    exact ⟨h.1 i, h.2 i⟩
  have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hZn : ‖Z‖ ≤ (27 : ℕ) * (B + ε) := by
    refine schur_test Z lab (fun u => Finset.Icc (u - 1) (u + 1)) (fun u => ?_) (fun u v huv => ?_)
      (fun i j hij => ?_) (add_nonneg hB hε) (fun u hu v _ => ?_)
    · rw [Pi.card_Icc]
      have h3 : ∀ i : Fin 3, (Finset.Icc ((u - 1) i) ((u + 1) i)).card = 3 := fun i => by
        rw [Int.card_Icc, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
        omega
      rw [Finset.prod_congr rfl fun i _ => h3 i]
      simp
    · rw [Finset.mem_Icc] at huv ⊢
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := huv.2 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at this ⊢
        omega
      · have := huv.1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at this ⊢
        omega
    · have hfarij : r < supDist i.1.1 j.1.1 := by
        by_contra hnear
        push Not at hnear
        apply hij
        have hd : supDist i.1.1 j.1.1 < ℓ := by exact_mod_cast lt_of_le_of_lt hnear hr
        have hdc : ∀ c, |j.1.1 c - i.1.1 c| < (ℓ : ℤ) := by
          intro c
          have h1 : (i.1.1 c - j.1.1 c).natAbs ≤ supDist i.1.1 j.1.1 :=
            Finset.le_sup (f := fun c => (i.1.1 c - j.1.1 c).natAbs) (Finset.mem_univ c)
          rw [abs_sub_comm, Int.abs_eq_natAbs]
          exact_mod_cast lt_of_le_of_lt h1 hd
        have hstep : ∀ s t : ℤ, t - s < ℓ → t / (ℓ : ℤ) ≤ s / (ℓ : ℤ) + 1 := by
          intro s t hst
          have h1 := Int.ediv_le_ediv hℓ0 (show t ≤ s + ℓ by omega)
          rwa [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hℓ0.ne'] at h1
        rw [Finset.mem_Icc]
        refine ⟨fun c => ?_, fun c => ?_⟩
        · have h1 := abs_lt.1 (hdc c)
          have := hstep (j.1.1 c - (a c + 1)) (i.1.1 c - (a c + 1)) (by omega)
          simp only [hlab, Pi.sub_apply, Pi.one_apply]
          omega
        · have h1 := abs_lt.1 (hdc c)
          have := hstep (i.1.1 c - (a c + 1)) (j.1.1 c - (a c + 1)) (by omega)
          simp only [hlab, Pi.add_apply, Pi.one_apply]
          omega
      simp only [hZ, hFar, Matrix.sub_apply, Matrix.of_apply, ite_eq_left hfarij, sub_self]
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.1 hu
      set lo : Fin 3 → ℤ := fun c => a c + 1 + min (u c * ℓ) (n - ℓ) with hlo
      set hi : Fin 3 → ℤ := fun c => lo c + ℓ - 1 with hhi
      have hu0 : ∀ c, 0 ≤ u c := by
        intro c
        rw [← hp]
        exact Int.ediv_nonneg (by have := (hcoord p.1 c).1; omega) hℓ0.le
      have hlohi : lo ≤ hi := fun c => by
        simp only [hhi]
        omega
      have hsub : box lo hi ⊆ Λ := by
        intro y hy
        rw [box, Finset.mem_Icc] at hy
        refine (Finset.ext_iff.1 hΛ y).2 ?_
        rw [cube, box, Finset.mem_Icc]
        have h0 : ∀ c, 0 ≤ min (u c * ℓ) ((n : ℤ) - ℓ) := fun c =>
          le_min (mul_nonneg (hu0 c) hℓ0.le) (by omega)
        refine ⟨fun c => ?_, fun c => ?_⟩
        · change a c + 1 ≤ y c
          have h1 : lo c ≤ y c := hy.1 c
          have h2 := h0 c
          simp only [hlo] at h1
          omega
        · change y c ≤ a c + n
          have h1 : y c ≤ hi c := hy.2 c
          have h2 := min_le_right (u c * ℓ) ((n : ℤ) - ℓ)
          simp only [hhi, hlo] at h1
          omega
      have hmem : ∀ i : Λ × Fin M, lab i = u → i.1.1 ∈ box lo hi := by
        intro i hi'
        rw [box, Finset.mem_Icc]
        have key : ∀ c, lo c ≤ i.1.1 c ∧ i.1.1 c ≤ hi c := by
          intro c
          have h1 : (i.1.1 c - (a c + 1)) / (ℓ : ℤ) = u c := congrFun hi' c
          have h2 := Int.mul_ediv_add_emod (i.1.1 c - (a c + 1)) ℓ
          have h3 := Int.emod_nonneg (i.1.1 c - (a c + 1)) hℓ0.ne'
          have h4 := Int.emod_lt_of_pos (i.1.1 c - (a c + 1)) hℓ0
          rw [h1, mul_comm] at h2
          have h5 := (hcoord i.1 c).2
          simp only [hhi, hlo]
          omega
        exact ⟨fun c => (key c).1, fun c => (key c).2⟩
      have hPP : proj (fun i => lab i = u) * orbProjSet M (box lo hi) = proj (fun i : Λ × Fin M => lab i = u) := by
        rw [proj, orbProjSet, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases h : lab i = u
        · rw [ite_eq_left (hmem i h), mul_one]
        · rw [ite_eq_right h, zero_mul]
      have hside : ∀ c, boxSide lo hi c = (ℓ : ℤ) := fun c => by
        simp only [boxSide, hhi]
        ring
      have h1 : proj (fun i => lab i = u) * Z * proj (fun i => lab i = v) =
          proj (fun i => lab i = u) * (orbProjSet M (box lo hi) * Φ) * proj (fun i => lab i = v) -
            proj (fun i => lab i = u) * Far * proj (fun i => lab i = v) := by
        rw [← Matrix.mul_assoc (proj _) (orbProjSet M (box lo hi)), hPP, hZ, Matrix.mul_sub, Matrix.sub_mul]
      have hcut : ∀ W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
          ‖proj (fun i => lab i = u) * W * proj (fun i => lab i = v)‖ ≤ ‖W‖ := by
        intro W
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) (norm_proj_le _)).trans ?_
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le _))
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add ((hcut _).trans (hbox lo hi hlohi hsub hside)) ((hcut _).trans hFarn))
  have hΦ : Φ = Z + Far := by rw [hZ, sub_add_cancel]
  rw [hΦ]
  exact (norm_add_le _ _).trans (add_le_add (by exact_mod_cast hZn) hFarn)

/-! ### Scales -/

/-- The numerical conditions on `L` used in the proof. -/
lemma large_facts {L : ℝ} (hL : Real.exp (10 ^ 7) ≤ L) {ν₀ : ℝ} (hν : 0 < ν₀) (hν' : ν₀ ≤ 1 / 10 ^ 16) :
    1 ≤ L ^ ν₀ ∧ (L ^ ν₀) ^ 4 ≤ L ∧ 28 ≤ (L / 2) ^ (1 / 10 ^ 4 : ℝ) ∧
      10 / 9 * (L ^ ν₀) ^ 2 ≤ ((L / 2) ^ (1 / 10 ^ 4 : ℝ)) ^ (1 / 20 : ℝ) := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlog : (10 : ℝ) ^ 7 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have hL1 : 1 ≤ L := (Real.one_le_exp (by positivity)).trans hL
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hhalf : Real.log (L / 2) = Real.log L - Real.log 2 := Real.log_div hL0.ne' two_ne_zero
  have hL2 : 0 < L / 2 := by positivity
  have hlin : ∀ t : ℝ, t ≤ 4 → t * ν₀ * Real.log L ≤ Real.log L / 10 ^ 15 := by
    intro t ht
    have h1 : t * ν₀ ≤ 1 / 10 ^ 15 := by
      have : t * ν₀ ≤ 4 * (1 / 10 ^ 16) := mul_le_mul ht hν' hν.le (by norm_num)
      refine this.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans_eq (by ring)
  have hR4 : (L ^ ν₀) ^ 4 = L ^ (ν₀ * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hR2 : (L ^ ν₀) ^ 2 = L ^ (ν₀ * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  refine ⟨Real.one_le_rpow hL1 hν.le, ?_, ?_, ?_⟩
  · rw [hR4]
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · refine (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hL2 _)).1 ?_
    rw [Real.log_rpow hL2, hhalf]
    have h28 : Real.log 28 ≤ 27 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 28 by norm_num)
      linarith
    linarith
  · rw [hR2, ← Real.rpow_mul hL2.le]
    refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hL2 _)).1 ?_
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL2, Real.log_rpow hL0, hhalf]
    have h109 : Real.log (10 / 9) ≤ 1 / 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      linarith
    have := hlin 2 (by norm_num)
    linarith

/-- The far blocks are negligible (proof of Lemma 8.15). -/
lemma far_bound {n M q Q : ℕ} {R h h₀ c L : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hlog : Real.log ((n : ℝ) + M) ≤ R)
    (hR : 1 ≤ R) (hR4 : R ^ 4 ≤ L) (hc : 0 < c) (hqQ : q ≤ Q) (hL : 6400 * (8 + (Q : ℝ)) / c ≤ L) (hh : 0 < h)
    (hh₀ : h ≤ 2 * h₀) (hLh : L / 4 ≤ h₀) :
    (n : ℝ) ^ 3 * M * ((n : ℝ) ^ q * R * (3 * R * h ^ 2 * Real.exp (-(c * (h₀ ^ 4 / 100) / (R ^ 3 * h ^ 2))))) ≤
      h ^ 2 := by
  set E := Real.exp (-(c * (h₀ ^ 4 / 100) / (R ^ 3 * h ^ 2))) with hE
  have hL0 : 0 ≤ L := (div_nonneg (by positivity) hc.le).trans hL
  have hR0 : 0 < R := by linarith
  have h00 : 0 < h₀ := by linarith
  have hnM : (n : ℝ) + M ≤ Real.exp R := (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have hn' : (n : ℝ) ≤ Real.exp R := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hnM
  have hM' : (M : ℝ) ≤ Real.exp R := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hnM
  have hpoly : (n : ℝ) ^ (3 + q) * M * (3 * R ^ 2) ≤ Real.exp ((8 + Q) * R) := by
    have h1 : (n : ℝ) ^ (3 + q) ≤ Real.exp R ^ (3 + Q) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _).trans
        (pow_le_pow_right₀ (Real.one_le_exp hR0.le) (by omega))
    have h3 : (3 : ℝ) ≤ Real.exp R ^ 2 := by
      have h4 : (2 : ℝ) ≤ Real.exp R := by
        have := Real.add_one_le_exp R
        linarith
      nlinarith
    have h5 : R ^ 2 ≤ Real.exp R ^ 2 := by
      have h4 : R ≤ Real.exp R := by
        have := Real.add_one_le_exp R
        linarith
      exact pow_le_pow_left₀ hR0.le h4 2
    have h6 : (8 + (Q : ℝ)) * R = ((3 + Q + 1 + 4 : ℕ) : ℝ) * R := by
      push_cast
      ring
    rw [h6, Real.exp_nat_mul, pow_add (Real.exp R) (3 + Q + 1) 4,
      pow_add (Real.exp R) (3 + Q) 1, pow_one, show Real.exp R ^ 4 = Real.exp R ^ 2 * Real.exp R ^ 2 by ring]
    exact mul_le_mul (mul_le_mul h1 hM' (Nat.cast_nonneg _) (by positivity))
      (mul_le_mul h3 h5 (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)
  have hexp : (8 + (Q : ℝ)) * R ≤ c * (h₀ ^ 4 / 100) / (R ^ 3 * h ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : h ^ 2 ≤ 4 * h₀ ^ 2 := by
      have := pow_le_pow_left₀ hh.le hh₀ 2
      linarith
    have h2 : 400 * (8 + (Q : ℝ)) * R ^ 4 ≤ c * h₀ ^ 2 := by
      have h3 : 6400 * (8 + (Q : ℝ)) ≤ L * c := (div_le_iff₀ hc).1 hL
      have h4 : L ^ 2 / 16 ≤ h₀ ^ 2 := by
        have := pow_le_pow_left₀ (div_nonneg hL0 (by norm_num)) hLh 2
        linarith
      calc 400 * (8 + (Q : ℝ)) * R ^ 4 ≤ 400 * (8 + (Q : ℝ)) * L := mul_le_mul_of_nonneg_left hR4 (by positivity)
        _ = 6400 * (8 + (Q : ℝ)) * L / 16 := by ring
        _ ≤ L * c * L / 16 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hL0) (by norm_num)
        _ = c * (L ^ 2 / 16) := by ring
        _ ≤ c * h₀ ^ 2 := mul_le_mul_of_nonneg_left h4 hc.le
    calc (8 + (Q : ℝ)) * R * (R ^ 3 * h ^ 2) = (8 + (Q : ℝ)) * R ^ 4 * h ^ 2 := by ring
      _ ≤ (8 + (Q : ℝ)) * R ^ 4 * (4 * h₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 400 * (8 + (Q : ℝ)) * R ^ 4 * h₀ ^ 2 / 100 := by ring
      _ ≤ c * h₀ ^ 2 * h₀ ^ 2 / 100 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)
      _ = c * (h₀ ^ 4 / 100) := by ring
  have hkey : (n : ℝ) ^ (3 + q) * M * (3 * R ^ 2) * E ≤ 1 := by
    have h1 : E ≤ Real.exp (-((8 + Q) * R)) := Real.exp_le_exp.2 (neg_le_neg hexp)
    refine (mul_le_mul hpoly h1 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (n : ℝ) ^ 3 * M * ((n : ℝ) ^ q * R * (3 * R * h ^ 2 * E))
      = ((n : ℝ) ^ (3 + q) * M * (3 * R ^ 2) * E) * h ^ 2 := by rw [pow_add]; ring
    _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hkey (sq_nonneg _)
    _ = h ^ 2 := one_mul _

/-! ### The entries of the weighted displaced matrix -/

lemma norm_weighted_entry_le {a : Fin 3 → ℤ} {n q : ℕ} (hΛ : Λ = cube a n) (hn : 1 ≤ n) (S : Matrix Λ Λ ℝ)
    (g₀ : Λ → ℂ) {R : ℝ} (hR : 0 ≤ R) (hW : ∀ x, weightField S g₀ x ≤ R) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (hk : multiIndexAbs k ≤ q) (hγ : 1 ≤ γ (multiIndexAbs k)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (i j : Λ × Fin M) : ‖weightedDisplaced S g₀ γ k G i j‖ ≤ (n : ℝ) ^ q * R * ‖G i j‖ := by
  have hentry : weightedDisplaced S g₀ γ k G i j = ((√(weightField S g₀ i.1) : ℝ) : ℂ) *
      (((γ (multiIndexAbs k) : ℂ))⁻¹ * ((displacementMonomial k (i.1.1 - j.1.1) : ℂ) * G i j)) *
        ((√(weightField S g₀ j.1) : ℝ) : ℂ) := by
    simp only [weightedDisplaced, orbDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, orbDisplaceNorm,
      Matrix.smul_apply, smul_eq_mul, orbDisplace]
  have hcoord : ∀ x : Λ, ∀ c, a c + 1 ≤ x.1 c ∧ x.1 c ≤ a c + n := by
    intro x c
    have h := (Finset.ext_iff.1 hΛ x.1).1 x.2
    rw [cube, box, Finset.mem_Icc] at h
    exact ⟨h.1 c, h.2 c⟩
  have hmono : ‖(displacementMonomial k (i.1.1 - j.1.1) : ℂ)‖ ≤ (n : ℝ) ^ q := by
    rw [displacementMonomial, Int.cast_prod, norm_prod]
    have h1 : ∀ c, ‖(((i.1.1 - j.1.1) c ^ k c : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ k c := by
      intro c
      rw [Int.cast_pow, norm_pow, Complex.norm_intCast]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      have h2 := hcoord i.1 c
      have h3 := hcoord j.1 c
      have h4 : |(i.1.1 - j.1.1) c| ≤ (n : ℤ) := by
        rw [Pi.sub_apply, abs_le]
        omega
      exact_mod_cast h4
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => h1 c).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by exact_mod_cast hn) hk
  have hsq : √(weightField S g₀ i.1) * √(weightField S g₀ j.1) ≤ R := by
    refine (mul_le_mul (Real.sqrt_le_sqrt (hW _)) (Real.sqrt_le_sqrt (hW _)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hR)
  have hinv : ‖((γ (multiIndexAbs k) : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ hγ
  rw [hentry, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ = (√(weightField S g₀ i.1) * √(weightField S g₀ j.1)) * (‖((γ (multiIndexAbs k) : ℂ))⁻¹‖ *
          ‖(displacementMonomial k (i.1.1 - j.1.1) : ℂ)‖) * ‖G i j‖ := by ring
    _ ≤ R * (1 * (n : ℝ) ^ q) * ‖G i j‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hsq (mul_le_mul hinv hmono (norm_nonneg _) zero_le_one)
          (by positivity) hR) (norm_nonneg _)
    _ = _ := by ring

lemma norm_weight_le (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {R : ℝ} (hW : ∀ x, weightField S g₀ x ≤ R) :
    ‖(orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ √R := by
  rw [orbDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hW _)

/-! ### The lemma -/

/-- **Lemma 8.15**. -/
theorem proof : QD.M2Interp.Stmt → QD.M2Inverses.Stmt → QD.Ward.Stmt → QD.M3HdruleClaim.Stmt →
    QD.M4BasicconsClaim.Stmt → QD.M4FamiliesClaim.Stmt → QD.M4RankClaim.Stmt → QD.SchattenInequalities.Stmt →
    QD.Operator.Stmt := by
  intro hInt hInv hWard _ hbc hfam hrank hSch
  obtain ⟨c₀, hc₀, hexpo⟩ := hInv.1
  refine ⟨c₀ / 3, by positivity, ?_⟩
  intro cstar hcs hcs' a b ha hab hb
  have hIq : ∀ q : ℕ, ∃ C : ℝ, 1 ≤ C ∧ (1 ≤ q →
      ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (p : ℝ), 1 ≤ p → ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k →
      multiIndexAbs k < q → ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      schattenNorm p (orbDisplace k Z) ≤ C * schattenNorm p Z ^ (1 - (multiIndexAbs k : ℝ) / q) *
        (max (max (schattenNorm p (orbDisplace (Pi.single 0 q) Z)) (schattenNorm p (orbDisplace (Pi.single 1 q) Z)))
          (schattenNorm p (orbDisplace (Pi.single 2 q) Z))) ^ ((multiIndexAbs k : ℝ) / q)) := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨C, _, hC⟩ := hInt q hq
      refine ⟨max 1 C, le_max_left _ _, fun _ Λ M p hp k hk0 hkq Z => ?_⟩
      have h := (hC (Λ × Fin M) (Λ × Fin M) (fun r => r.1.1) (fun r => r.1.1) Z).2.1 p hp k hk0 hkq
      have hnn : ∀ W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, 0 ≤ schattenNorm p W := fun W =>
        (norm_nonneg _).trans ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp W)
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (hnn _) _)) (Real.rpow_nonneg (le_max_of_le_right (hnn _)) _))
    · exact ⟨1, le_rfl, fun h => absurd h hq⟩
  choose C₀ hC₀1 hC₀ using hIq
  refine ⟨fun q => 27 * C₀ q + 28, fun q => by linarith [hC₀1 q], ?_⟩
  intro qpol qstar fo
  obtain ⟨L₁, hL₁, hrk⟩ := hrank cstar hcs hcs' a b ha hab hb
  set Q : ℕ := qstar + fo.sum with hQ
  refine ⟨max (max L₁ (Real.exp (10 ^ 7))) (6400 * (8 + (Q : ℝ)) / (c₀ / 3)),
    le_trans hL₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2
    H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax Cd further hfc hcont hjump S z R G₀ G hf htf h hJ hdf ff fF Fams γf
    ordOf h₀ 𝒦 tests basic
  have hLL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLe : Real.exp (10 ^ 7) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLQ : 6400 * (8 + (Q : ℝ)) / (c₀ / 3) ≤ L := le_trans (le_max_right _ _) hL
  have hL2 : 2 ≤ L := hL₁.trans hLL₁
  obtain ⟨hR1, hR4, hf28, hfR⟩ := large_facts hLe hν hν'
  change 1 ≤ R at hR1
  change R ^ 4 ≤ L at hR4
  change 10 / 9 * R ^ 2 ≤ _ at hfR
  have hR0 : 0 < R := by linarith
  have hS : ∀ x y, 0 ≤ S x y := fun x y =>
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg x y
  have hpos : ∀ t ≤ sFin, 0 < 1 - t + η := by
    intro t ht
    rcases hη.eq_or_lt with h0 | h0
    · have := hη0 h0.symm
      linarith
    · linarith
  have hh0 : 0 < h := Real.rpow_pos_of_pos (hpos s hs2) _
  
  have hclass : BasicBounds n L R h G₀ G → ‖G‖ ≤ 10 / 9 * R * h ^ 2 := by
    intro hbas
    have hcons := hbc cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη
      hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbas
    obtain ⟨hunit, hdiff, _, hlow⟩ := QD.Lib.shiftedArg_ward H' hH' S hS (by linarith : s ≤ 1) (z := z) hη g₀ g hg
      hR1 (fun x => (hcons x).2.2.1) (fun x => (hcons x).2.2.2.2.2)
    have hw := (QD.Lib.ward_matrix _ _ hunit hdiff).1
    have h1 := norm_le_of_ward G (fun p => z.im + (1 - s) * (S *ᵥ fun y => (g y).im) p.1)
      (δ := 9 / 10 * R⁻¹ * (h ^ 2)⁻¹) (by positivity) (fun p => hlow p.1) hw
    refine h1.trans_eq ?_
    field_simp
  refine ⟨hclass, fun hbasic htests => ?_⟩
  have hbas := hbasic.1
  have hG := hclass hbas
  have hcons := hbc cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbas
  have hfamF := hfam cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump
  have hlog : Real.log ((n : ℝ) + M) ≤ R := hbas.1
  have hLh : L / 2 ≤ h := hbas.2.1
  have hh1 : 1 ≤ h := by linarith
  have hrankF := hrk qpol qstar Cd fo ν₀ hν hν' L hLL₁ n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn
    hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hLh
  change ∀ Λ' ∈ 𝒦, ((M : ℝ) * Λ'.card) ^ (1 / (2 * (qpol : ℝ))) ≤ fF ^ (1 / 20 : ℝ) at hrankF
  have hqpol : 1 ≤ qpol := by
    cases hcc : cont
    · exact (hjump hcc).2.2.1
    · rw [(hcont hcc).2.2.2.1]
      norm_num
  set p : ℝ := 2 * (qpol : ℝ) with hp
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ qpol := by exact_mod_cast hqpol
    linarith
  have hqstar : 1 ≤ qstar := by
    cases hcc : cont
    · exact (hjump hcc).2.2.2.2.1
    · exact (hcont hcc).2.2.2.2.2.1
  -- the displacement factor
  have hbase : (L / 2) ^ (1 / 10 ^ 4 : ℝ) ≤ fF := by
    cases hcc : cont
    · have e : fF = M4.fJump L := by simp [fF, ff, hcc]
      rw [e]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    · have e : fF = M4.fCont h := by simp [fF, ff, hcc, h]
      rw [e]
      exact Real.rpow_le_rpow (by positivity) hLh (by positivity)
  have hf28' : 28 ≤ fF := hf28.trans hbase
  have hf1 : 1 ≤ fF := by linarith
  have hf0 : 0 < fF := by linarith
  have hfR' : 10 / 9 * R ^ 2 ≤ fF ^ (1 / 20 : ℝ) :=
    hfR.trans (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have hWR : ∀ x, weightField S g₀ x ≤ R := fun x => (hcons x).2.2.2.1
  -- the tests
  have hGor : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ‖G'‖ ≤ 10 / 9 * R * h ^ 2 := by
    intro G' hG'
    rcases hG' with rfl | rfl
    · exact hG
    · rwa [Matrix.l2_opNorm_conjTranspose]
  have htest : ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ,
      multiIndexAbs k = ordOf F → ∀ Λ' ∈ 𝒦,
      schattenNorm p (orbProjSet M Λ' * weightedDisplaced S g₀ (γf F s) k G') ≤ fF * h ^ 2 ∧
      schattenNorm p (weightedDisplaced S g₀ (γf F s) k G' * orbProjSet M Λ') ≤ fF * h ^ 2 := by
    intro F hF G' hG' k hk Λ' hΛ'
    have hpc : cont = true → p = 2 * ((10 ^ 9 : ℕ) : ℝ) := fun hcc => by
      rw [hp, (hcont hcc).2.2.2.1]
    cases hcc : cont
    · have hFn : F = none := by
        rcases hF with h1 | h1
        · exact h1
        · exact absurd h1.1 (by simp [hcc])
      subst hFn
      have ht : M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax := by
        simpa [tests, hcc] using htests
      have hmem : (γf none s, k) ∈ jumpTested L (heightLength (1 - s) 0) qstar qmax := by
        refine ⟨by simp [γf, htf, hcc], ?_, ?_⟩
        · exact hk.symm.le
        · rw [hk]
          exact (hjump hcc).2.2.2.2.2
      have h𝒦 : Λ' = Λ := by simpa [𝒦, hcc] using hΛ'
      have h1 := ((ht G' hG').2 _ hmem).2 Λ' (by rw [h𝒦]; exact Set.mem_singleton _)
      have e : fF = M4.fJump L := by simp [fF, ff, hcc]
      rw [e, hp]
      unfold SchattenTest at h1
      rw [one_mul, max_le_iff] at h1
      exact h1
    · have ht : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
        simpa [tests, hcc] using htests
      have hmem : (γf F s, k) ∈ continuationTested J h hJ qstar Cd further := by
        rcases hF with h1 | ⟨_, F', hF', h1⟩
        · subst h1
          exact Or.inl ⟨by simp [γf, hcc, hdf, h, hf], hk⟩
        · subst h1
          exact Or.inr ⟨F', hF', rfl, hk⟩
      have h𝒦 : M4.IsContinuationBox Λ n h₀ Λ' := by simpa [𝒦, hcc] using hΛ'
      have h1 := ((ht G' hG').2 _ hmem).2 Λ' h𝒦
      have e : fF = M4.fCont h := by simp [fF, ff, hcc, h]
      rw [e, hpc hcc]
      unfold SchattenTest at h1
      rw [one_mul, max_le_iff] at h1
      exact h1
  -- the families
  have hord : ∀ F ∈ Fams, 1 ≤ ordOf F ∧ ordOf F ≤ Q := by
    intro F hF
    rcases hF with h1 | ⟨hcc, F', hF', h1⟩
    · subst h1
      exact ⟨hqstar, by simp only [ordOf, hQ]; omega⟩
    · subst h1
      refine ⟨hqstar.trans ((hcont hcc).2.2.2.2.2.2.2 F' hF').1, ?_⟩
      have h2 : F'.1 ∈ fo := (List.of_mem_zip (a := F'.1) (b := F'.2) hF').1
      have h3 := List.le_sum_of_mem h2
      simp only [ordOf, hQ]
      omega
  have hγ : ∀ F ∈ Fams, 1 ≤ γf F s 1 ∧ ∀ j ≤ ordOf F, γf F s j = γf F s 1 ^ j := by
    intro F hF
    obtain ⟨h1, h2, h3⟩ := hfamF F hF
    exact ⟨hh1.trans (h2.trans h1), h3⟩
  -- order zero and interpolation
  have hschatten : ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ,
      multiIndexAbs k ≤ ordOf F → ∀ Λ' ∈ 𝒦,
      let B := C₀ (ordOf F) * fF ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / ordOf F) * h ^ 2
      schattenNorm p (orbProjSet M Λ' * weightedDisplaced S g₀ (γf F s) k G') ≤ B ∧
      schattenNorm p (weightedDisplaced S g₀ (γf F s) k G' * orbProjSet M Λ') ≤ B := by
    intro F hF G' hG' k hk Λ' hΛ' B
    set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ)) with hD
    set Φ₀ := D * G' * D with hΦ₀
    set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Λ' with hP
    have hΦ₀n : ‖Φ₀‖ ≤ 10 / 9 * R ^ 2 * h ^ 2 := by
      have hDn : ‖D‖ ≤ √R := norm_weight_le S g₀ hWR
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hDn (hGor G' hG') (norm_nonneg _)
        (Real.sqrt_nonneg _))) hDn (norm_nonneg _) (by positivity)).trans_eq ?_
      have := Real.mul_self_sqrt hR0.le
      linear_combination (10 / 9 * R * h ^ 2) * this
    have hPn : schattenNorm p P ≤ fF ^ (1 / 20 : ℝ) :=
      (schatten_orbProjSet_le Λ' (by linarith)).trans (hrankF Λ' hΛ')
    have hnn : ∀ W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, 0 ≤ schattenNorm p W := fun W =>
      (norm_nonneg _).trans ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp1 W)
    have hrank0 : fF ^ (1 / 20 : ℝ) * (10 / 9 * R ^ 2 * h ^ 2) ≤ fF ^ (1 / 10 : ℝ) * h ^ 2 := by
      have e : fF ^ (1 / 10 : ℝ) = fF ^ (1 / 20 : ℝ) * fF ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hf0]
        norm_num
      rw [e, mul_assoc (fF ^ (1 / 20 : ℝ))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfR' (sq_nonneg _)) (Real.rpow_nonneg hf0.le _)
    have h0l : schattenNorm p (P * Φ₀) ≤ fF ^ (1 / 10 : ℝ) * h ^ 2 :=
      ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.1 p hp1 P Φ₀).trans
        ((mul_le_mul hPn hΦ₀n (norm_nonneg _) (Real.rpow_nonneg hf0.le _)).trans hrank0)
    have h0r : schattenNorm p (Φ₀ * P) ≤ fF ^ (1 / 10 : ℝ) * h ^ 2 := by
      refine ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.1 p hp1 Φ₀ P).trans ?_
      rw [mul_comm]
      exact (mul_le_mul hPn hΦ₀n (norm_nonneg _) (Real.rpow_nonneg hf0.le _)).trans hrank0
    have hdl : ∀ k : Fin 3 → ℕ, P * weightedDisplaced S g₀ (γf F s) k G' =
        ((γf F s (multiIndexAbs k) : ℂ))⁻¹ • orbDisplace k (P * Φ₀) := by
      intro k
      have e := orbDisplace_diagonal (M := M) (Λ := Λ) (fun i => if i.1.1 ∈ Λ' then 1 else 0) (fun _ => 1) k Φ₀
      rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_one] at e
      rw [weightedDisplaced_eq, Matrix.mul_smul, ← hD, ← hΦ₀]
      exact congrArg _ e.symm
    have hdr : ∀ k : Fin 3 → ℕ, weightedDisplaced S g₀ (γf F s) k G' * P =
        ((γf F s (multiIndexAbs k) : ℂ))⁻¹ • orbDisplace k (Φ₀ * P) := by
      intro k
      have e := orbDisplace_diagonal (M := M) (Λ := Λ) (fun _ => 1) (fun i => if i.1.1 ∈ Λ' then 1 else 0) k Φ₀
      rw [Matrix.diagonal_one, Matrix.one_mul, Matrix.one_mul] at e
      rw [weightedDisplaced_eq, Matrix.smul_mul, ← hD, ← hΦ₀]
      exact congrArg _ e.symm
    have hcore := schatten_orders (Λ := Λ) (M := M) hSch (hord F hF).1
      (fun p hp k h0 h1 Z => hC₀ (ordOf F) (hord F hF).1 Λ M p hp k h0 h1 Z) (hC₀1 _) hp1 (h := h) hf1 (hγ F hF).1
      (γf F s) (hγ F hF).2
    constructor
    · rw [hdl]
      refine hcore (P * Φ₀) h0l (fun k hk => ?_) k hk
      rw [← hdl]
      exact (htest F hF G' hG' k hk Λ' hΛ').1
    · rw [hdr]
      refine hcore (Φ₀ * P) h0r (fun k hk => ?_) k hk
      rw [← hdr]
      exact (htest F hF G' hG' k hk Λ' hΛ').2
  -- (8.23)
  have hcombes : cont = true → ∀ x y : Λ,
      ‖block G x y‖ ≤ 3 * R * h ^ 2 * Real.exp (-(c₀ / 3 * supDist x.1 y.1 / (R ^ 3 * h ^ 2))) := by
    intro hcc x y
    have hcons' := QD.Lib.shiftedArg_ward H' hH' S hS (by linarith : s ≤ 1) (z := z) hη g₀ g hg hR1
      (fun x => (hcons x).2.2.1) (fun x => (hcons x).2.2.2.2.2)
    set A := shiftedArg H' S s z g with hA
    have hrange : IsRangeOne H' := (hcont hcc).2.2.2.2.1
    have hblockA : ∀ x y : Λ, x ≠ y → block A x y = block H' x y := by
      intro x y hxy
      ext i j
      have hne : ((x, i) : Λ × Fin M) ≠ (y, j) := fun h => hxy (congrArg Prod.fst h)
      simp [hA, block, shiftedArg, orbDiag, Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne]
    have hA1 : OrbHasRange 1 A := by
      intro x y hxy
      have h1 : 1 < supDist x.1 y.1 := by exact_mod_cast hxy
      obtain ⟨hne, hnb⟩ := not_isNNBond_of_one_lt_supDist h1
      have hxy' : x ≠ y := fun h => hne (congrArg Subtype.val h)
      rw [hblockA x y hxy']
      exact hrange x y hxy' hnb
    have hoff : ∀ x y : Λ, x ≠ y → matOpNorm (block A x y) ≤ R ^ 2 := by
      intro x y hxy
      have h1 : block A x y = block (H' - ∑ w : Λ, siteProj M w * H' * siteProj M w) x y := by
        rw [hblockA x y hxy]
        ext i j
        have h2 : (∑ w : Λ, siteProj M w * H' * siteProj M w) (x, i) (y, j) = 0 := by
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases hx : x = w
          · have hy : y ≠ w := fun h => hxy (hx.trans h.symm)
            simp [hy]
          · simp [hx]
        simp only [block, Matrix.sub_apply, h2, sub_zero]
      rw [h1]
      exact (QD.Lib.norm_block_le _ x y).trans (hbasic.2 hcc)
    have hx := hexpo Λ M A (R ^ 2) (10 / 9 * R * h ^ 2) hcons'.1 hA1 (sq_nonneg _) hoff hG x y
    change matOpNorm (block G x y) ≤ _ at hx
    refine hx.trans (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    · have : 0 ≤ R * h ^ 2 := by positivity
      linarith
    · have h1 : 1 + R ^ 2 * (10 / 9 * R * h ^ 2) ≤ 3 * (R ^ 3 * h ^ 2) := by
        have : 1 ≤ R ^ 3 * h ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (one_le_pow₀ hh1)
        linarith
      have h2 : c₀ / 3 * supDist x.1 y.1 / (R ^ 3 * h ^ 2) = c₀ * supDist x.1 y.1 / (3 * (R ^ 3 * h ^ 2)) := by
        field_simp
      rw [h2, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) h1)
  -- the operator norm on a box of `𝒦` equal to the whole cube
  have hwhole : ∀ (W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (B : ℝ), schattenNorm p (orbProjSet M Λ * W) ≤ B →
      ‖W‖ ≤ B := by
    intro W B hW
    rw [orbProjSet_self, Matrix.one_mul] at hW
    exact ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp1 W).trans hW
  -- the operator norm
  have hop : ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ,
      multiIndexAbs k ≤ ordOf F → ∀ B : ℝ, 0 ≤ B →
      (∀ Λ' ∈ 𝒦, schattenNorm p (orbProjSet M Λ' * weightedDisplaced S g₀ (γf F s) k G') ≤ B) →
      ‖weightedDisplaced S g₀ (γf F s) k G'‖ ≤ B ∨
        ‖weightedDisplaced S g₀ (γf F s) k G'‖ ≤ 27 * (B + h ^ 2) + h ^ 2 := by
    intro F hF G' hG' k hk B hB hbox
    set Φ := weightedDisplaced S g₀ (γf F s) k G' with hΦ
    cases hcc : cont
    · refine Or.inl (hwhole Φ B (hbox Λ ?_))
      simp [𝒦, hcc]
    obtain ⟨a₀, ha₀⟩ := hΛ
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · have : IsEmpty Λ := by
        refine ⟨fun x => ?_⟩
        have h := (Finset.ext_iff.1 ha₀ x.1).1 x.2
        rw [cube, box, Finset.mem_Icc] at h
        have h1 := h.1 0
        have h2 := h.2 0
        simp only [hn0, Nat.cast_zero, add_zero] at h1 h2
        omega
      have h0 : Φ = 0 := Subsingleton.elim _ _
      exact Or.inl (by rw [h0, norm_zero]; exact hB)
    set ℓ : ℕ := ⌈h₀ ^ 4⌉₊ with hℓ
    have hsI : 0 < 1 - sIn + η := hpos sIn (by linarith)
    have hb₀ : h₀ ≤ h ∧ h ≤ 2 * h₀ :=
      doublingStart_bounds (Real.rpow_pos_of_pos hsI _) (heightLength_le hs1 (hpos s hs2))
        (heightLength_le hs2 (hpos sFin le_rfl)) (heightLength_lt hsF (hpos sFin le_rfl))
    have hh₀L : L / 4 ≤ h₀ := by linarith [hb₀.2]
    have hh₀1 : 1 ≤ h₀ := by
      have h1 : (4 : ℝ) ≤ Real.exp (10 ^ 7) := by
        have := Real.add_one_le_exp (10 ^ 7 : ℝ)
        exact le_trans (by norm_num) this
      linarith
    have hℓ1 : 1 ≤ ℓ := Nat.one_le_ceil_iff.2 (by positivity)
    have h𝒦 : ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → box lo hi ⊆ Λ → (∀ i, boxSide lo hi i = ((min n ℓ : ℕ) : ℤ)) →
        box lo hi ∈ 𝒦 := by
      intro lo hi h1 h2 h3
      simp only [𝒦, hcc, ite_true]
      exact ⟨h2, lo, hi, h1, rfl, h3⟩
    rcases le_or_gt n ℓ with hnℓ | hnℓ
    · refine Or.inl (hwhole Φ B (hbox Λ ?_))
      have h1 := h𝒦 (fun i => a₀ i + 1) (fun i => a₀ i + n) (fun i => by
          change a₀ i + 1 ≤ a₀ i + n
          omega) (le_of_eq ha₀.symm) (fun i => by
          rw [min_eq_left hnℓ]
          simp only [boxSide]
          ring)
      rwa [show box (fun i => a₀ i + 1) (fun i => a₀ i + n) = Λ from ha₀.symm] at h1
    have hr : h₀ ^ 4 / 100 < (ℓ : ℝ) := by
      have h1 : h₀ ^ 4 ≤ ℓ := Nat.le_ceil _
      have h2 : 0 < h₀ ^ 4 := by positivity
      linarith
    set E₀ := 3 * R * h ^ 2 * Real.exp (-(c₀ / 3 * (h₀ ^ 4 / 100) / (R ^ 3 * h ^ 2))) with hE₀
    have hentryG : ∀ i j : Λ × Fin M, h₀ ^ 4 / 100 < supDist i.1.1 j.1.1 → ‖G' i j‖ ≤ E₀ := by
      intro i j hij
      have key : ∀ i j : Λ × Fin M, h₀ ^ 4 / 100 < supDist i.1.1 j.1.1 → ‖G i j‖ ≤ E₀ := by
        intro i j hij
        have h1 : ‖G i j‖ ≤ ‖block G i.1 j.1‖ := QD.Lib.Walk.norm_entry_le_norm (block G i.1 j.1) i.2 j.2
        refine h1.trans ((hcombes hcc i.1 j.1).trans ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij.le (by positivity)) (by positivity)
      rcases hG' with h1 | h1
      · rw [h1]
        exact key i j hij
      · rw [Set.mem_singleton_iff.1 h1, Matrix.conjTranspose_apply, norm_star]
        refine key j i ?_
        have hsymm : supDist j.1.1 i.1.1 = supDist i.1.1 j.1.1 := by
          unfold supDist
          exact Finset.sup_congr rfl fun c _ => by rw [← Int.natAbs_neg, neg_sub]
        rwa [hsymm]
    have hγk : 1 ≤ γf F s (multiIndexAbs k) := by
      rw [(hγ F hF).2 _ hk]
      exact one_le_pow₀ (hγ F hF).1
    have hfar : ∀ i j : Λ × Fin M, h₀ ^ 4 / 100 < supDist i.1.1 j.1.1 →
        ‖Φ i j‖ ≤ (n : ℝ) ^ ordOf F * R * E₀ := by
      intro i j hij
      refine (norm_weighted_entry_le ha₀ hn S g₀ hR0.le hWR (γf F s) k hk hγk G' i j).trans ?_
      exact mul_le_mul_of_nonneg_left (hentryG i j hij) (by positivity)
    have hcardΛ : Λ.card = n ^ 3 := by
      rw [ha₀, cube, box, Pi.card_Icc]
      have h1 : ∀ i : Fin 3, (Finset.Icc (a₀ i + 1) (a₀ i + n)).card = n := fun i => by
        rw [Int.card_Icc]
        omega
      rw [Finset.prod_congr rfl fun i _ => h1 i]
      simp
    have hcard : (Fintype.card (Λ × Fin M) : ℝ) * ((n : ℝ) ^ ordOf F * R * E₀) ≤ h ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcardΛ, Nat.cast_mul, Nat.cast_pow]
      exact far_bound hn hM hlog hR1 hR4 (by positivity) (hord F hF).2 hLQ hh0 hb₀.2 hh₀L
    refine Or.inr (opNorm_of_boxes ha₀ hℓ1 hnℓ hr Φ (by positivity) hB hfar hcard fun lo hi h1 h2 h3 => ?_)
    refine ((hSch (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.2.2.2 p hp1 _).trans
      (hbox _ (h𝒦 lo hi h1 h2 fun i => ?_))
    rw [min_eq_right hnℓ.le]
    exact h3 i
  refine ⟨?_, ?_, fun hcc x y => hcombes hcc x y⟩
  · intro F hF G' hG' k hk Φ bd
    have hfe : 1 ≤ fF ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / ordOf F) :=
      Real.one_le_rpow hf1 (by positivity)
    set e := fF ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / ordOf F) with he
    have hC := hC₀1 (ordOf F)
    have hBbd : C₀ (ordOf F) * e * h ^ 2 ≤ bd :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (sq_nonneg _)
    refine ⟨fun Λ' hΛ' => ?_, ?_, fun hkq => ?_⟩
    · have h1 := hschatten F hF G' hG' k hk Λ' hΛ'
      exact ⟨h1.1.trans hBbd, h1.2.trans hBbd⟩
    · rcases hop F hF G' hG' k hk (C₀ (ordOf F) * e * h ^ 2)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
        (fun Λ' hΛ' => (hschatten F hF G' hG' k hk Λ' hΛ').1) with h1 | h1
      · exact h1.trans hBbd
      · refine h1.trans ?_
        have h2 : h ^ 2 ≤ e * h ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hfe
        have h3 : bd = 27 * (C₀ (ordOf F) * e * h ^ 2) + 28 * (e * h ^ 2) := by
          change (27 * C₀ (ordOf F) + 28) * e * h ^ 2 = _
          ring
        linarith
    · have h2 : h ^ 2 ≤ fF * h ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hf1
      have h3 : 28 * h ^ 2 ≤ fF * h ^ 2 := mul_le_mul_of_nonneg_right hf28' (sq_nonneg _)
      have h4 : 0 ≤ fF * h ^ 2 := mul_nonneg hf0.le (sq_nonneg _)
      change ‖Φ‖ ≤ 28 * fF * h ^ 2
      rcases hop F hF G' hG' k hk (fF * h ^ 2) h4 (fun Λ' hΛ' => (htest F hF G' hG' k hkq Λ' hΛ').1) with h1 | h1
      · exact h1.trans (by linarith)
      · exact h1.trans (by linarith)
  · intro hcc G' hG' k hk1 hk2
    have h4 : 0 ≤ fF * h ^ 2 := mul_nonneg hf0.le (sq_nonneg _)
    have ht : M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax := by
      simpa [tests, hcc] using htests
    have hmem : (γf none s, k) ∈ jumpTested L (heightLength (1 - s) 0) qstar qmax :=
      ⟨by simp [γf, htf, hcc], hk1, hk2⟩
    have h1 := ((ht G' hG').2 _ hmem).2 Λ (Set.mem_singleton _)
    have e : fF = M4.fJump L := by simp [fF, ff, hcc]
    unfold SchattenTest at h1
    rw [one_mul, max_le_iff] at h1
    change ‖weightedDisplaced S g₀ (γf none s) k G'‖ ≤ 28 * fF * h ^ 2
    have h2 := hwhole _ (fF * h ^ 2) (by rw [e, hp]; exact h1.1)
    linarith

end QD.Operator
