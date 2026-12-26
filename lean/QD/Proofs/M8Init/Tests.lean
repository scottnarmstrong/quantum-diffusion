module

public import QD.Proofs.M8Init.Bounds
public import QD.Lib.M8Shared
public import QD.Lib.BlockSchur
public import QD.Lib.SchattenNorm
public import QD.Lib.Shells
public import QD.Lib.Walk

/-!
# Lemma 13.4: the four tests and (8.11) from the two block bounds (proof of Lemma 13.4)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.M3

namespace QD.M8Init

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Cpr Cvol θ L : ℝ} {qStar qin : ℕ}
  {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The distance is symmetric. -/
lemma supDist_symm (x y : Fin 3 → ℤ) : supDist x y = supDist y x := by
  unfold supDist
  exact Finset.sup_congr rfl fun i _ => by omega

/-- A displacement monomial is at most the distance to the power of the order. -/
lemma abs_mono_le (k : Fin 3 → ℕ) (x y : Fin 3 → ℤ) :
    |(displacementMonomial k (x - y) : ℝ)| ≤ (supDist x y : ℝ) ^ multiIndexAbs k := by
  unfold displacementMonomial multiIndexAbs
  simp only [Pi.sub_apply]
  push_cast
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have h1 : (x i - y i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  have h2 : (((x i - y i).natAbs : ℕ) : ℝ) ≤ (supDist x y : ℝ) := by exact_mod_cast h1
  refine le_trans (le_of_eq ?_) h2
  rw [Nat.cast_natAbs]
  push_cast
  rfl

/-- The blocks of the displaced matrices at the tested orders are a high negative power of `L`. -/
lemma block_displaced_le (h : Large Cpr Cvol θ L qStar qin) (hG : Decays Cpr qin L (L ^ ((10 : ℝ) ^ (-16 : ℤ))) G)
    (k : Fin 3 → ℕ) (hk : qStar ≤ multiIndexAbs k) (hkL : (multiIndexAbs k : ℝ) ≤ L) (x y : Λ) :
    ‖block (orbDisplaceNorm (jumpDenominators L L qStar) k G) x y‖ ≤ L ^ (-(10 * Cvol + 10)) := by
  have hden := jumpDen_pos h.one_le qStar (multiIndexAbs k)
  have e : block (orbDisplaceNorm (jumpDenominators L L qStar) k G) x y =
      (((jumpDenominators L L qStar (multiIndexAbs k) : ℂ))⁻¹ * (displacementMonomial k (x.1 - y.1) : ℂ)) •
        block G x y := by
    ext a b
    simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [e, norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg hden.le]
  refine le_trans ?_ (mult_bound h hG x y hk hkL)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_mono_le k x.1 y.1) (inv_nonneg.2 hden.le)) (norm_nonneg _)

/-- The fourth-power sum of the profile over the sites. -/
lemma sum_profile_le (h : Large Cpr Cvol θ L qStar qin) (hcard : (Fintype.card Λ : ℝ) ≤ L ^ Cvol) (y : Λ) :
    ∑ x : Λ, profile Cpr qin L x.1 y.1 ^ 4 ≤ L ^ (13 / 10 : ℝ) := by
  have hL := h.pos
  set D : ℝ := L ^ (1 + 1 / 5 : ℝ) with hD
  set F : ℕ → ℝ := fun j => if (j : ℝ) ≤ D then ((1 + (j : ℝ)) ^ 2)⁻¹ else 0 with hF
  have hF0 : ∀ j, 0 ≤ F j := by
    intro j
    simp only [hF]
    split_ifs
    · positivity
    · exact le_rfl
  have hCpr : 0 ≤ Cpr := zero_le_one.trans h.cpr
  have hterm : ∀ x : Λ, profile Cpr qin L x.1 y.1 ^ 4 ≤ F (supDist x.1 y.1) + L ^ (-Cvol) := by
    intro x
    have hp0 : 0 ≤ profile Cpr qin L x.1 y.1 := by
      unfold profile
      positivity
    have hp1 : profile Cpr qin L x.1 y.1 ≤ 1 :=
      QD.Lib.ProfileBounds.profile_le_one hCpr (Nat.cast_nonneg _) hL.le _ _
    by_cases hd : (supDist x.1 y.1 : ℝ) ≤ D
    · have h1 : profile Cpr qin L x.1 y.1 ^ 4 ≤ F (supDist x.1 y.1) := by
        simp only [hF, ite_eq_left hd]
        have h2 : profile Cpr qin L x.1 y.1 ≤ (1 + (supDist x.1 y.1 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          unfold profile
          refine mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one_of_one_le_of_nonpos ?_ (neg_nonpos.2 (by positivity)))
          have : 0 ≤ (supDist x.1 y.1 : ℝ) / (Cpr * qin * L) := by positivity
          linarith
        refine (pow_le_pow_left₀ hp0 h2 4).trans_eq ?_
        have h3 : (0 : ℝ) ≤ 1 + (supDist x.1 y.1 : ℝ) := by positivity
        rw [← Real.rpow_natCast ((1 + (supDist x.1 y.1 : ℝ)) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul h3,
          ← Real.rpow_natCast (1 + (supDist x.1 y.1 : ℝ)) 2, ← Real.rpow_neg h3]
        norm_num
      exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg hL.le _))
    · push Not at hd
      have h1 := h.profile_far (x := x.1) (y := y.1) (c := 1 / 5) hd.le (a := 0)
        (by rw [Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _)
      rw [Nat.cast_zero, Real.rpow_zero, one_mul, zero_sub] at h1
      have h2 : L * L ^ (1 / 5 * -((qin : ℝ) / 2)) ≤ L ^ (-Cvol) := by
        nth_rewrite 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL]
        refine h.mono ?_
        have hb := h.star_big
        have hi := h.inn
        have hq : (0 : ℝ) ≤ qStar := Nat.cast_nonneg _
        have hv := h.vol
        norm_num at hi hb ⊢
        linarith
      have h3 : profile Cpr qin L x.1 y.1 ^ 4 ≤ profile Cpr qin L x.1 y.1 :=
        pow_le_of_le_one hp0 hp1 (by norm_num)
      exact (h3.trans (h1.trans h2)).trans (le_add_of_nonneg_left (hF0 _))
  have hsum : ∑ x : Λ, F (supDist x.1 y.1) ≤ 27 * (D + 1) := by
    rw [Finset.sum_coe_sort Λ (fun w => F (supDist w y.1))]
    obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ y.1 F hF0
    refine hN.trans ?_
    have hD0 : 0 ≤ D := Real.rpow_nonneg hL.le _
    have h1 : ∀ j ∈ Finset.range N, 27 * (1 + (j : ℝ)) ^ 2 * F j =
        if j ∈ Finset.range (⌊D⌋₊ + 1) then 27 else 0 := by
      intro j _
      have e : j ∈ Finset.range (⌊D⌋₊ + 1) ↔ (j : ℝ) ≤ D := by
        rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hD0]
      simp only [e, hF]
      split_ifs
      · have : (1 + (j : ℝ)) ^ 2 ≠ 0 := by positivity
        rw [mul_assoc, mul_inv_cancel₀ this, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have h2 : ((Finset.range N ∩ Finset.range (⌊D⌋₊ + 1)).card : ℝ) ≤ D + 1 := by
      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range N) (s₂ := Finset.range (⌊D⌋₊ + 1)))
      rw [Finset.card_range] at h3
      have h4 : ((Finset.range N ∩ Finset.range (⌊D⌋₊ + 1)).card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast h3
      linarith [Nat.floor_le hD0]
    exact (mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 27)).trans_eq (by ring)
  have htail : (Fintype.card Λ : ℝ) * L ^ (-Cvol) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hL.le _)).trans_eq ?_
    rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
  have hD1 : 1 ≤ D := Real.one_le_rpow h.one_le (by norm_num)
  calc ∑ x : Λ, profile Cpr qin L x.1 y.1 ^ 4 ≤ ∑ x : Λ, (F (supDist x.1 y.1) + L ^ (-Cvol)) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = (∑ x : Λ, F (supDist x.1 y.1)) + Fintype.card Λ * L ^ (-Cvol) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 55 * D := by linarith
    _ ≤ L ^ (1 / 10 : ℝ) * D := mul_le_mul_of_nonneg_right h.room (zero_le_one.trans hD1)
    _ = L ^ (13 / 10 : ℝ) := by
        rw [hD, ← Real.rpow_add hL]
        norm_num

/-- The four tests of Definition 8.5 with jumps, with right sides multiplied by `θ`. -/
lemma orbital_tests (h : Large Cpr Cvol θ L qStar qin) (hcard : (Fintype.card Λ : ℝ) ≤ L ^ Cvol)
    (hMv : (M : ℝ) ≤ L ^ Cvol) (hG : Decays Cpr qin L (L ^ ((10 : ℝ) ^ (-16 : ℤ))) G) (S : Matrix Λ Λ ℝ) (g : Λ → ℂ)
    (hW : ∀ x, 0 ≤ QD.M4.weightField S g x ∧ QD.M4.weightField S g x ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ)))
    (hU : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), IsUnitVec ψ →
      (L ^ ((10 : ℝ) ^ (-16 : ℤ)))⁻¹ ≤ QD.M4.testU G x₀ ψ)
    {hh : ℝ} (hhh : L ^ 2 / 3 ≤ hh ^ 2) {qpol qm : ℕ} (hq : 1 ≤ qpol) (hqm : (qm : ℝ) ≤ L) :
    QD.M4.OrbitalTestsAt θ S g G G hh (QD.M4.bJump L) (QD.M4.fJump L) (fun _ => QD.M4.wJump L hh) qpol
      (QD.M4.jumpTested L L qStar qm) {Λ} := by
  have hL := h.pos
  have hθ := h.theta_pos
  have hinv := h.inv_le
  have hrad := h.radius_le_self
  have hR1 := h.one_le_radius
  have hv := h.vol
  set R := L ^ ((10 : ℝ) ^ (-16 : ℤ)) with hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set K : ℝ := 10 * Cvol + 10 with hK
  have hL6 := h.base
  have hhh1 : L ≤ hh ^ 2 := by
    refine le_trans ?_ hhh
    rw [le_div_iff₀ (by norm_num), sq]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hL6) hL.le
  intro G' hG'
  have hdec : Decays Cpr qin L R G' := by
    rcases hG' with rfl | rfl
    exacts [hG, hG.conjTranspose]
  have hblock : ∀ p ∈ QD.M4.jumpTested L L qStar qm, ∀ x y : Λ,
      ‖block (orbDisplaceNorm p.1 p.2 G') x y‖ ≤ L ^ (-K) := by
    rintro ⟨γ, k⟩ ⟨rfl, hk1, hk2⟩ x y
    exact block_displaced_le h hdec k hk1 (le_trans (by exact_mod_cast hk2) hqm) x y
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · have h1 : ∀ x, columnWeight G' x₀ ψ x ^ 2 ≤ R ^ 4 * profile Cpr qin L x.1 x₀.1 ^ 4 := by
      intro x
      have h2 := (QD.Lib.SiteFacts.columnWeight_le G' x₀ x ψ hψ).trans (pow_le_pow_left₀ (norm_nonneg _) (hdec x x₀).1 2)
      have h0 : 0 ≤ columnWeight G' x₀ ψ x := by
        unfold columnWeight euclidNormSq
        positivity
      exact (pow_le_pow_left₀ h0 h2 2).trans_eq (by ring)
    have h3 : R ^ 4 ≤ L ^ (4 / 100 : ℝ) := by
      refine (pow_le_pow_left₀ hR0.le h.radius_le 4).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num
    have h4 : ∑ x, columnWeight G' x₀ ψ x ^ 2 ≤ L ^ (134 / 100 : ℝ) := by
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul h3 (sum_profile_le h hcard x₀)
        (Finset.sum_nonneg fun _ _ => Even.pow_nonneg (by decide) _) (Real.rpow_nonneg hL.le _)).trans_eq ?_
      rw [← Real.rpow_add hL]
      norm_num
    refine h4.trans ?_
    unfold QD.M4.wJump
    have h5 : L ^ (134 / 100 : ℝ) = L ^ (-(58 / 100) : ℝ) * (L ^ (-(8 / 100) : ℝ) * L ^ 2) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL, ← Real.rpow_add hL]
      norm_num
    have h6 : L ^ (-(58 / 100) : ℝ) ≤ θ / 100 := (h.mono (by norm_num)).trans h.small
    have h7 : 0 ≤ L ^ (-(8 / 100) : ℝ) := Real.rpow_nonneg hL.le _
    rw [h5]
    refine (mul_le_mul_of_nonneg_right h6 (mul_nonneg h7 (sq_nonneg _))).trans ?_
    have h8 : L ^ 2 ≤ 3 * hh ^ 2 := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg (div_nonneg hθ.le (by norm_num : (0 : ℝ) ≤ 100)) h7)
    have h10 : 0 ≤ θ * (L ^ (-(8 / 100) : ℝ) * hh ^ 2) := mul_nonneg hθ.le (mul_nonneg h7 (sq_nonneg _))
    linarith
  · unfold QD.M4.ColumnTest
    have h1 : ∀ x, QD.M4.weightField S g x * columnWeight (orbDisplaceNorm p.1 p.2 G') x₀ ψ x ≤
        R * (L ^ (-K)) ^ 2 := by
      intro x
      refine mul_le_mul (hW x).2 ((QD.Lib.SiteFacts.columnWeight_le _ x₀ x ψ hψ).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hblock p hp x x₀) 2)) (by
          unfold columnWeight euclidNormSq
          positivity) hR0.le
    have h2 : ∑ x, QD.M4.weightField S g x * columnWeight (orbDisplaceNorm p.1 p.2 G') x₀ ψ x ≤
        L ^ (-1 : ℝ) := by
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : (L ^ (-K)) ^ 2 = L ^ (-(2 * K)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        ring_nf
      rw [h3]
      refine (mul_le_mul hcard (mul_le_mul_of_nonneg_right hrad (Real.rpow_nonneg hL.le _))
        (mul_nonneg hR0.le (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg hL.le _)).trans ?_
      nth_rewrite 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      refine h.mono ?_
      linarith
    refine h2.trans ((hinv.trans (by linarith)).trans (le_mul_of_one_le_right hθ.le ?_))
    exact (mul_inv_cancel₀ hR0.ne').symm.le.trans
      (mul_le_mul (hrad.trans hhh1) (hU x₀ ψ hψ) (inv_nonneg.2 hR0.le) (sq_nonneg _))
  · unfold QD.M4.bJump
    refine (hblock p hp x y).trans ?_
    have h1 : L ^ (-K) = L ^ (-K + 1 / 100) * L ^ (-(1 / 100) : ℝ) := by
      rw [← Real.rpow_add hL]
      ring_nf
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le _)
    exact ((h.mono (by linarith)).trans hinv).trans (by linarith)
  · rw [Set.mem_singleton_iff] at hΛ'
    subst hΛ'
    have hone : (orbProjSet M Λ' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) = 1 := by
      rw [orbProjSet, ← Matrix.diagonal_one]
      congr 1
      funext q
      rw [ite_eq_left q.1.2]
    unfold QD.M4.SchattenTest
    rw [hone, Matrix.one_mul, Matrix.mul_one, max_self]
    set Gk := orbDisplaceNorm p.1 p.2 G' with hGk
    set Φ := QD.M4.weightedDisplaced S g p.1 p.2 G' with hΦ
    have hGn : ‖Gk‖ ≤ (Fintype.card Λ' : ℝ) * L ^ (-K) := by
      refine QD.Lib.BlockSchur.norm_le_of_block_le Gk (fun _ _ => L ^ (-K)) _
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL.le _)) (fun _ _ => Real.rpow_nonneg hL.le _)
        (fun _ _ => rfl) (fun _ => ?_) (hblock p hp)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hD : ‖(orbDiag (fun x => ((√(QD.M4.weightField S g x) : ℝ) : ℂ)) :
        Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ)‖ ≤ √R := by
      refine QD.Lib.M8Shared.norm_diagonal_le_of (Real.sqrt_nonneg _) fun q => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hW q.1).2
    have hΦn : ‖Φ‖ ≤ R * ‖Gk‖ := by
      rw [hΦ, QD.M4.weightedDisplaced, ← hGk]
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) hD
        (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans_eq ?_
      rw [mul_right_comm, Real.mul_self_sqrt hR0.le]
    have h2 : schattenNorm (2 * qpol) Φ ≤ hsNorm Φ := by
      rw [← QD.Lib.SchattenNorm.schattenNorm_two_eq_hsNorm]
      refine QD.Lib.SchattenNorm.schattenNorm_le_schattenNorm_two ?_ Φ
      have : (1 : ℝ) ≤ qpol := by exact_mod_cast hq
      linarith
    have h3 : hsNorm Φ ≤ (Fintype.card (Λ' × Fin M) : ℝ) * ‖Φ‖ := by
      unfold hsNorm
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), ?_⟩
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.Walk.norm_entry_le_norm Φ i j) 2).trans_eq ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have h4 : (Fintype.card (Λ' × Fin M) : ℝ) ≤ L ^ Cvol * L ^ Cvol := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul hcard hMv (Nat.cast_nonneg _) (Real.rpow_nonneg hL.le _)
    have h5 : schattenNorm (2 * qpol) Φ ≤ L ^ (-1 : ℝ) := by
      refine (h2.trans h3).trans ?_
      have h6 : ‖Φ‖ ≤ L * (L ^ Cvol * L ^ (-K)) :=
        hΦn.trans (mul_le_mul hrad (hGn.trans (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hL.le _)))
          (norm_nonneg _) hL.le)
      refine (mul_le_mul h4 h6 (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hL.le _))).trans ?_
      nth_rewrite 3 [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
      refine h.mono ?_
      linarith
    refine h5.trans ((hinv.trans (by linarith)).trans (le_mul_of_one_le_right hθ.le ?_))
    have h7 : 1 ≤ QD.M4.fJump L := Real.one_le_rpow h.one_le (by positivity)
    exact one_le_mul_of_one_le_of_one_le h7 (h.one_le.trans hhh1)

/-- (8.11) at the orders `0 < |k| < q_*`, from (8.18) near the diagonal and the profile far from it. -/
lemma low_orders (h : Large Cpr Cvol θ L qStar qin) (hM : 1 ≤ M) (hcard : (Fintype.card Λ : ℝ) ≤ L ^ Cvol)
    (hG : Decays Cpr qin L (L ^ ((10 : ℝ) ^ (-16 : ℤ))) G) (W : Λ → ℝ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ))) (y : Λ) {m hh : ℝ}
    (hm : (L ^ ((10 : ℝ) ^ (-16 : ℤ)))⁻¹ ≤ m)
    (hleft : ∑ x, W x * QD.Lib.Resolvent.blockSq G y x ≤ L ^ 2 * m)
    (hright : ∑ x, W x * QD.Lib.Resolvent.blockSq G x y ≤ L ^ 2 * m) (hhh : L ^ 2 / 3 ≤ hh ^ 2)
    (k : Fin 3 → ℕ) (hk0 : 0 < multiIndexAbs k) (hk : multiIndexAbs k < qStar) :
    ∑ x, W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / jumpDenominators L L qStar (multiIndexAbs k) ^ 2) *
        (QD.Lib.Resolvent.blockSq G x y + QD.Lib.Resolvent.blockSq G y x) ≤ θ * hh ^ 2 * m := by
  have hL := h.pos
  have hθ := h.theta_pos
  have hinv := h.inv_le
  have hrad := h.radius_le_self
  have hR1 := h.one_le_radius
  have hv := h.vol
  set R := L ^ ((10 : ℝ) ^ (-16 : ℤ)) with hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set K : ℝ := 10 * Cvol + 10 with hK
  set a := multiIndexAbs k with ha
  set γ := jumpDenominators L L qStar a with hγ
  have hγ0 : 0 < γ := jumpDen_pos h.one_le qStar a
  set ε : ℝ := L ^ (-(2 / 10 ^ 8 : ℝ)) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hL.le _
  have hB0 : ∀ u v : Λ, 0 ≤ QD.Lib.Resolvent.blockSq G u v := fun u v => QD.Lib.Resolvent.blockSq_nonneg G u v
  have hterm : ∀ x : Λ, W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ ^ 2) *
        (QD.Lib.Resolvent.blockSq G x y + QD.Lib.Resolvent.blockSq G y x) ≤
      ε * (W x * QD.Lib.Resolvent.blockSq G x y + W x * QD.Lib.Resolvent.blockSq G y x) +
        2 * R * L ^ (-(2 * K)) := by
    intro x
    set d : ℝ := (supDist x.1 y.1 : ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hmono : (displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ ^ 2 ≤ (d ^ a / γ) ^ 2 := by
      rw [div_pow, ← sq_abs]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_mono_le k x.1 y.1) 2) (sq_nonneg _)
    have hmono0 : 0 ≤ (displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ ^ 2 := by positivity
    have hsum0 := add_nonneg (hB0 x y) (hB0 y x)
    have hW0 := (hW x).1
    have htail : 0 ≤ 2 * R * L ^ (-(2 * K)) := mul_nonneg (by positivity) (Real.rpow_nonneg hL.le _)
    have hmain : 0 ≤ ε * (W x * QD.Lib.Resolvent.blockSq G x y + W x * QD.Lib.Resolvent.blockSq G y x) :=
      mul_nonneg hε0 (add_nonneg (mul_nonneg hW0 (hB0 x y)) (mul_nonneg hW0 (hB0 y x)))
    by_cases hnear : d ≤ L ^ (1 + 1 / 10 ^ 8 : ℝ)
    · have h1 : d ^ a / γ ≤ L ^ (-((a : ℝ) / 10 ^ 8)) := by
        rw [div_le_iff₀ hγ0]
        refine (pow_le_pow_left₀ hd0 hnear a).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (jumpDen_ge h.one_le qStar a) (Real.rpow_nonneg hL.le _))
        rw [← Real.rpow_natCast (L ^ (1 + 1 / 10 ^ 8 : ℝ)), ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
        refine h.mono ?_
        have h0 : (0 : ℝ) ≤ ((a - qStar : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have h2 : (d ^ a / γ) ^ 2 ≤ ε := by
        refine (pow_le_pow_left₀ (div_nonneg (pow_nonneg hd0 _) hγ0.le) h1 2).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        refine h.mono ?_
        have h0 : (1 : ℝ) ≤ a := by exact_mod_cast hk0
        push_cast
        linarith
      refine le_trans ?_ (le_add_of_nonneg_right htail)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono.trans h2) hW0) hsum0).trans_eq ?_
      ring
    · push Not at hnear
      have ha2 : a ≤ 2 * qStar := by omega
      have h1 : ∀ u v : Λ, supDist u.1 v.1 = supDist x.1 y.1 →
          (d ^ a / γ) ^ 2 * QD.Lib.Resolvent.blockSq G u v ≤ L ^ (-(2 * K)) := by
        intro u v huv
        have e : d = (supDist u.1 v.1 : ℝ) := by rw [huv]
        have h2 := far_bound h hG u v ha2 (e ▸ hnear.le)
        rw [← e, ← hγ, ← hK] at h2
        have h3 := pow_le_pow_left₀ (mul_nonneg (div_nonneg (pow_nonneg hd0 _) hγ0.le) (norm_nonneg _)) h2 2
        rw [mul_pow] at h3
        refine (mul_le_mul_of_nonneg_left (blockSq_le hM G u v) (sq_nonneg _)).trans (h3.trans_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        ring_nf
      have h4 := h1 x y rfl
      have h5 := h1 y x (supDist_symm _ _)
      have h6 : (d ^ a / γ) ^ 2 * (QD.Lib.Resolvent.blockSq G x y + QD.Lib.Resolvent.blockSq G y x) ≤
          2 * L ^ (-(2 * K)) := by
        rw [mul_add]
        linarith
      refine le_trans ?_ (le_add_of_nonneg_left hmain)
      rw [mul_assoc]
      refine (mul_le_mul (hW x).2 ((mul_le_mul_of_nonneg_right hmono hsum0).trans h6)
        (mul_nonneg hmono0 hsum0) hR0.le).trans_eq ?_
      ring
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hm0 : 0 < m := (inv_pos.2 hR0).trans_le hm
  have h1 : ε * (∑ x, W x * QD.Lib.Resolvent.blockSq G x y + ∑ x, W x * QD.Lib.Resolvent.blockSq G y x) ≤
      θ / 100 * (L ^ 2 * m + L ^ 2 * m) :=
    mul_le_mul h.small (add_le_add hright hleft)
      (add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hW x).1 (hB0 x y))
        (Finset.sum_nonneg fun x _ => mul_nonneg (hW x).1 (hB0 y x))) (div_nonneg hθ.le (by norm_num))
  have h2 : (Fintype.card Λ : ℝ) * (2 * R * L ^ (-(2 * K))) ≤ 2 * L ^ (-1 : ℝ) := by
    have h3 : (Fintype.card Λ : ℝ) * (R * L ^ (-(2 * K))) ≤ L ^ (-1 : ℝ) := by
      refine (mul_le_mul hcard (mul_le_mul_of_nonneg_right hrad (Real.rpow_nonneg hL.le _))
        (mul_nonneg hR0.le (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg hL.le _)).trans ?_
      nth_rewrite 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      refine h.mono ?_
      linarith
    linarith
  have h4 : 1 ≤ L ^ 2 * m := by
    have h5 : L⁻¹ ≤ m := (inv_anti₀ hR0 hrad).trans hm
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg L)
    rw [sq, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one] at h6
    rw [sq]
    exact h.one_le.trans h6
  have h7 : L ^ 2 * m ≤ 3 * (hh ^ 2 * m) := by
    have := mul_le_mul_of_nonneg_right (show L ^ 2 ≤ 3 * hh ^ 2 by linarith) hm0.le
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hθ.le
  have h9 := mul_le_mul_of_nonneg_left h4 hθ.le
  rw [mul_assoc θ]
  linarith

end QD.M8Init
