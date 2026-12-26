module

public import QD.Statements.M8.M8Init
public import QD.Statements.M4.Ward
public import QD.Statements.M4.M4RankClaim
public import QD.Proofs.M8Init.Decay
public import QD.Proofs.M8Init.Tests
public import QD.Lib.M8Lengths
public import QD.Lib.M8Shared
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.SiteFacts

/-!
# Proof of lemma Lemma 13.4 (13.4): the tests before the first correction
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Init

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `U(ψ) ≥ R⁻¹` for a unit vector. -/
lemma testU_ge {R : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : Λ}
    (h1 : (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) {ψ : Fin M → ℂ} (hψ : QD.M3.IsUnitVec ψ) :
    R⁻¹ ≤ QD.M4.testU G x ψ := by
  have h2 := h1.re_dotProduct_nonneg ψ
  have h3 : star ψ ⬝ᵥ ψ = 1 := by
    have : star ψ ⬝ᵥ ψ = ((QD.M3.euclidNormSq ψ : ℝ) : ℂ) := by
      unfold QD.M3.euclidNormSq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [this, hψ, Complex.ofReal_one]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h3, smul_eq_mul,
    mul_one, map_sub] at h2
  unfold QD.M4.testU
  exact sub_nonneg.1 h2

/-- Right sides multiplied by a smaller factor give a stronger test; a factor below one gives the strict test. -/
lemma tests_mono {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {θ₀ θ h b f : ℝ}
    {w : ℝ → ℝ} {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hθ : θ₀ ≤ θ) (hw : ∀ U, 0 ≤ w U) (hb : 0 ≤ b) (hf : 0 ≤ f * h ^ 2)
    (hU : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), QD.M3.IsUnitVec ψ → 0 ≤ QD.M4.testU G₀ x₀ ψ)
    (H : QD.M4.OrbitalTestsAt θ₀ S g₀ G₀ G h b f w qpol 𝒯 𝒦) :
    QD.M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := H G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · exact le_trans (h1 x₀ ψ hψ).1 (mul_le_mul_of_nonneg_right hθ (hw _))
  · exact le_trans ((h1 x₀ ψ hψ).2 p hp)
      (mul_le_mul_of_nonneg_right hθ (mul_nonneg (sq_nonneg _) (hU x₀ ψ hψ)))
  · exact le_trans ((h2 p hp).1 x y) (mul_le_mul_of_nonneg_right hθ hb)
  · exact le_trans ((h2 p hp).2 Λ' hΛ') (mul_le_mul_of_nonneg_right hθ hf)

lemma tests_strict {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {θ₀ h b f : ℝ}
    {w : ℝ → ℝ} {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hθ : θ₀ < 1) (hw : ∀ U, 0 < w U) (hb : 0 < b) (hf : 0 < f * h ^ 2) (hh : 0 < h ^ 2)
    (hU : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), QD.M3.IsUnitVec ψ → 0 < QD.M4.testU G₀ x₀ ψ)
    (H : QD.M4.OrbitalTestsAt θ₀ S g₀ G₀ G h b f w qpol 𝒯 𝒦) :
    QD.M8.OrbitalTestsStrictAt S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := H G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · exact lt_of_le_of_lt (h1 x₀ ψ hψ).1 (mul_lt_of_lt_one_left (hw _) hθ)
  · exact lt_of_le_of_lt ((h1 x₀ ψ hψ).2 p hp) (mul_lt_of_lt_one_left (mul_pos hh (hU x₀ ψ hψ)) hθ)
  · exact lt_of_le_of_lt ((h2 p hp).1 x y) (mul_lt_of_lt_one_left hb hθ)
  · exact lt_of_le_of_lt ((h2 p hp).2 Λ' hΛ') (mul_lt_of_lt_one_left hf hθ)

/-- The large-length facts hold eventually. -/
lemma eventually_large (Cpr Cvol θ : ℝ) (hθ : 0 < θ) (qStar qin : ℕ) :
    ∀ᶠ L : ℝ in atTop, 1000000 ≤ L ∧ (55 : ℝ) ≤ L ^ (1 / 10 : ℝ) ∧ (Cpr * qin) ^ qin ≤ L ∧
      L ^ (-(2 / 10 ^ 8 : ℝ)) ≤ θ / 100 ∧ (qStar : ℝ) + 3 * (2 * Cvol * Real.log L + 3) ≤ L := by
  have h1 : ∀ᶠ L : ℝ in atTop, (55 : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 55
  have h2 : ∀ᶠ L : ℝ in atTop, L ^ (-(2 / 10 ^ 8 : ℝ)) ≤ θ / 100 :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 / 10 ^ 8)).eventually_le_const (by positivity)
  have h3 : ∀ᶠ L : ℝ in atTop, (qStar : ℝ) + 3 * (2 * Cvol * Real.log L + 3) ≤ L := by
    have h4 : (fun L : ℝ => 6 * Cvol * Real.log L) =o[atTop] (fun L : ℝ => L) :=
      Real.isLittleO_log_id_atTop.const_mul_left _
    filter_upwards [h4.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 * ((qStar : ℝ) + 9)),
      eventually_ge_atTop 0] with L h5 h6 h7
    rw [Real.norm_eq_abs, Real.norm_of_nonneg h7] at h5
    have h8 := le_of_abs_le h5
    linarith
  filter_upwards [eventually_ge_atTop 1000000, h1, eventually_ge_atTop ((Cpr * qin) ^ qin), h2, h3]
    with L a b c d e
  exact ⟨a, b, c, d, e⟩

theorem proof : QD.Ward.Stmt → QD.M4RankClaim.Stmt → QD.M8Init.Stmt := by
  intro _ _ cstar hc0 _ a b _ _ _ Cpr hCpr _ _ _ _ _
  refine ⟨1 / 16, by norm_num, le_rfl, fun μ hμ0 _ => ⟨μ / 2, by positivity, by linarith, fun μ₀ _ hμ₀ b₁ b₂ _ _
    Cvol _ qpol hqpol => ⟨0, fun qStar _ qin cbox _ Cgrid _ θ hθ => ?_⟩⟩⟩
  set θ₀ : ℝ := min θ (min (1 / 2) ((3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 200)) with hθ₀
  have hc3 : (0 : ℝ) < (3 : ℝ) ^ (-(2 * (qStar : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hθ₀0 : 0 < θ₀ := lt_min hθ (lt_min (by norm_num) (by positivity))
  have hθ₀θ : θ₀ ≤ θ := min_le_left _ _
  have hθ₀2 : θ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₀3 : θ₀ ≤ (3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 200 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (eventually_large Cpr Cvol θ₀ hθ₀0 qStar qin)
  set e : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with he
  have he0 : 0 < e := by positivity
  refine ⟨max 1 ((max L₀ 1) ^ e⁻¹), fun M hM Θ ℓ hset _ E _ Λ _ hcube Λobs _ _ c hc hdeg 𝒢 _ hord => ?_⟩
  intro S 𝒬 ℓin s₀ jfin H₀ hH₀ hrange hinit g₀ hg₀ qm
  have hM1r : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  obtain ⟨hLe, hℓinℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hLL₀ : max L₀ 1 ≤ ℓin := by
    have h0 : (0 : ℝ) ≤ max L₀ 1 := zero_le_one.trans (le_max_right _ _)
    refine le_trans ?_ hLe
    rw [← he]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) ((le_max_right _ _).trans hM) he0.le
    rwa [Real.rpow_inv_rpow h0 he0.ne'] at h1
  obtain ⟨hbase, hroom, hconst, hsmall, hqmL⟩ := hL₀ ℓin ((le_max_left _ _).trans hLL₀)
  have hL1 : 1 < ℓin := lt_of_lt_of_le (by norm_num) hbase
  have hL0 : 0 < ℓin := zero_lt_one.trans hL1
  obtain ⟨hsum, _, hstar, hinn⟩ := hord
  change Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol at hsum
  have hΘ0 : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hset.2.2.2.1
  have hn0 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) _
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by linarith [sq_nonneg (M : ℝ)]
  have hℓC : ℓ ≤ ℓin ^ Cvol := by
    refine le_trans ?_ hℓ2
    rw [sq]
    exact le_mul_of_one_le_left (zero_le_one.trans hℓ1) hℓ1
  have hvol : 2 ≤ Cvol := by
    have h1 : ℓin ^ (2 : ℝ) ≤ ℓin ^ Cvol := by
      rw [Real.rpow_two]
      exact (pow_le_pow_left₀ hL0.le hℓinℓ 2).trans hℓ2
    exact (Real.rpow_le_rpow_left_iff hL1).1 h1
  have hcard : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hcube, Nat.cast_pow]
    linarith [sq_nonneg (M : ℝ), sq_nonneg ℓ]
  have hMv : (M : ℝ) ≤ ℓin ^ Cvol := by
    have h1 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hM1r
    linarith [sq_nonneg ℓ]
  have hlarge : Large Cpr Cvol θ₀ ℓin qStar qin := by
    refine ⟨hbase, hroom, hconst, hsmall, hCpr, hvol, ?_, hinn, hθ₀2⟩
    norm_num at hstar ⊢
    linarith
  have hqpol1 : 1 ≤ qpol := by
    have : (1 : ℝ) ≤ qpol := by
      norm_num at hqpol
      linarith
    exact_mod_cast this
  have hqm : (qm : ℝ) ≤ ℓin := by
    have h1 := QD.Lib.M8Shared.correctionsFrom_le (t := s₀) hL1.le (zero_le_two.trans hvol) hℓC
    have e1 : (qm : ℝ) = qStar + 3 * (M8.correctionsFrom ℓ ℓin s₀ : ℝ) := by
      simp only [qm, M8.qMax]
      push_cast
      rfl
    rw [e1]
    linarith
  set R : ℝ := ℓin ^ ((10 : ℝ) ^ (-16 : ℤ)) with hR
  have hR1 : 1 ≤ R := hlarge.one_le_radius
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hτ : 1 - s₀ = (ℓin ^ 2)⁻¹ := by
    have : ℓin ^ (-2 : ℝ) = (ℓin ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
    change 1 - (1 - ℓin ^ (-2 : ℝ)) = _
    rw [this, sub_sub_cancel]
  have hτ0 : (0 : ℝ) < (ℓin ^ 2)⁻¹ := by positivity
  have hτ1 : (ℓin ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le)
  have hs0 : 0 ≤ s₀ := by linarith
  have hs1 : s₀ ≤ 1 := by linarith
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS0 : ∀ x y : Λ, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg
  have hS1 : ∀ x : Λ, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hht : heightLength (1 - s₀) 0 = ℓin := by
    rw [heightLength, add_zero, hτ, Real.rpow_neg hτ0.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv,
      Real.sqrt_sq hL0.le]
  -- everything at one parameter
  have key : ∀ j, j ≤ jfin →
      let z := M8.param E ℓ j
      let G := shiftedResolvent H₀ S s₀ z (g₀ j)
      let h := heightLength (1 - s₀) (M8.eta ℓ j)
      M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z H₀ (g₀ j) ∧ 0 < h ∧ z.im = M8.eta ℓ j ∧
        QD.M4.OrbitalTestsAt θ₀ S (g₀ j) G G h (QD.M4.bJump ℓin) (QD.M4.fJump ℓin) (fun _ => QD.M4.wJump ℓin h) qpol
          (QD.M4.jumpTested ℓin ℓin qStar qm) {Λ} ∧
        (∀ (x₀ : Λ) (ψ : Fin M → ℂ), QD.M3.IsUnitVec ψ → 0 < QD.M4.testU G x₀ ψ) ∧
        (∀ y, 0 < (g₀ j y).im) ∧
        ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
          ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qStar → ∀ y : Λ,
            ∑ x, QD.M4.weightField S (g₀ j) x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
                QD.M3.jumpDenominators ℓin ℓin qStar (multiIndexAbs k) ^ 2) *
              (twoRes G' G'ᴴ x y + twoRes G' G'ᴴ y x).re ≤ θ₀ * h ^ 2 * (g₀ j y).im := by
    intro j hj z G h
    obtain ⟨g, hg, hcl⟩ := hinit.2 j hj
    have hgg : g = g₀ j :=
      QD.Lib.UpperUniqueHermitian.upperSolution_unique hM1 hH₀ hcf hdeg hs0 hs1 hg (hg₀ j hj)
    subst hgg
    have hcl' := hcl
    obtain ⟨⟨hHR, him, hprof⟩, _⟩ := hcl'
    change ‖H₀‖ ≤ R at hHR
    change ∀ x, (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef at him
    change ∀ x y : Λ, ‖block G x y‖ ≤ R * profile Cpr qin ℓin x.1 y.1 at hprof
    have hsol : SolvesShifted H₀ S s₀ z (g₀ j) := hg.2.1
    have hzim : z.im = M8.eta ℓ j := by
      simp [z, M8.param, -Complex.ofReal_mul]
    have hη0 : 0 ≤ M8.eta ℓ j := by
      unfold M8.eta
      positivity
    have hη2 : M8.eta ℓ j ≤ 2 * (ℓin ^ 2)⁻¹ := by
      have h1 := QD.Lib.M8Shared.eta_le hL1.le hℓinℓ hj
      rwa [Real.rpow_neg hL0.le, Real.rpow_two] at h1
    have hbase0 : 0 < (ℓin ^ 2)⁻¹ + M8.eta ℓ j := add_pos_of_pos_of_nonneg hτ0 hη0
    have hhpos : 0 < h := by
      change 0 < (1 - s₀ + M8.eta ℓ j) ^ (-(1 / 2 : ℝ))
      rw [hτ]
      exact Real.rpow_pos_of_pos hbase0 _
    have hh2 : h ^ 2 = ((ℓin ^ 2)⁻¹ + M8.eta ℓ j)⁻¹ := by
      change ((1 - s₀ + M8.eta ℓ j) ^ (-(1 / 2 : ℝ))) ^ 2 = _
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hbase0.le]
      norm_num [Real.rpow_neg_one]
    have hhh : ℓin ^ 2 / 3 ≤ h ^ 2 := by
      rw [hh2]
      have e1 : ℓin ^ 2 / 3 = (3 * (ℓin ^ 2)⁻¹)⁻¹ := by
        rw [mul_inv, inv_inv, div_eq_inv_mul]
      rw [e1]
      exact inv_anti₀ hbase0 (by linarith)
    have hg_im := QD.Lib.SiteFacts.im_g_bounds hM1 hsol.2 him
    have hW : ∀ x, R⁻¹ ≤ QD.M4.weightField S (g₀ j) x ∧ QD.M4.weightField S (g₀ j) x ≤ R := by
      intro x
      have e1 : ∀ r : ℝ, ∑ y, S x y * r = r := fun r => by rw [← Finset.sum_mul, hS1, one_mul]
      constructor
      · refine (e1 R⁻¹).symm.le.trans (Finset.sum_le_sum fun y _ => ?_)
        exact mul_le_mul_of_nonneg_left (hg_im y).1 (hS0 x y)
      · refine le_trans (Finset.sum_le_sum fun y _ => ?_) (e1 R).le
        exact mul_le_mul_of_nonneg_left (hg_im y).2 (hS0 x y)
    have hWnn : ∀ x, 0 ≤ QD.M4.weightField S (g₀ j) x := fun x => (inv_nonneg.2 hR0.le).trans (hW x).1
    have hU : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), QD.M3.IsUnitVec ψ → R⁻¹ ≤ QD.M4.testU G x₀ ψ :=
      fun x₀ ψ hψ => testU_ge (him x₀).1 hψ
    set D : Λ → ℝ := fun y => z.im + (1 - s₀) * (S *ᵥ fun y' => (g₀ j y').im) y with hD
    have hDW : ∀ y, (ℓin ^ 2)⁻¹ * QD.M4.weightField S (g₀ j) y ≤ D y := by
      intro y
      change _ ≤ z.im + (1 - s₀) * QD.M4.weightField S (g₀ j) y
      rw [hτ]
      exact le_add_of_nonneg_left (hzim ▸ hη0)
    have hδ : 0 < (R * ℓin ^ 2)⁻¹ := by positivity
    have hDδ : ∀ y, (R * ℓin ^ 2)⁻¹ ≤ D y := by
      intro y
      refine le_trans ?_ (hDW y)
      rw [mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (hW y).1 hτ0.le
    have hdec : Decays Cpr qin ℓin R G := by
      intro x y
      refine ⟨hprof x y, ?_⟩
      have ht1 : 1 / (108 * R ^ 2 * ℓin ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR1))
          (one_le_pow₀ hL1.le)
      have htR : 108 * (1 / (108 * R ^ 2 * ℓin ^ 2)) * R ≤ (R * ℓin ^ 2)⁻¹ := by
        refine le_of_eq ?_
        field_simp
      have h1 := block_decay hH₀ hrange hR0.le hHR S s₀ z (g₀ j) hsol.1 hδ hDδ (by positivity) ht1 htR x y
      refine h1.trans_eq ?_
      rw [div_inv_eq_mul, one_div_mul_eq_div]
      ring
    have htests := orbital_tests hlarge hcard hMv hdec S (g₀ j) (fun x => ⟨hWnn x, (hW x).2⟩) hU hhh
      hqpol1 hqm
    have hward := QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM1 hH₀ S s₀ hs0 hs1 z
      (hzim ▸ hη0) (g₀ j) hsol (fun y => hδ.trans_le (hDδ y))
    refine ⟨hcl, hhpos, hzim, htests, fun x₀ ψ hψ => (inv_pos.2 hR0).trans_le (hU x₀ ψ hψ),
      fun y => (inv_pos.2 hR0).trans_le (hg_im y).1, ?_⟩
    have hsumW : ∀ (B : Λ → ℝ), (∀ x, 0 ≤ B x) → ∀ m : ℝ, m = ∑ x, B x * D x →
        ∑ x, QD.M4.weightField S (g₀ j) x * B x ≤ ℓin ^ 2 * m := by
      intro B hB m hm
      rw [hm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hDW x) (mul_nonneg (sq_nonneg ℓin) (hB x))
      refine le_trans (le_of_eq ?_) (h1.trans_eq (by ring))
      field_simp
    have hlow : ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qStar → ∀ y : Λ,
        ∑ x, QD.M4.weightField S (g₀ j) x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
            QD.M3.jumpDenominators ℓin ℓin qStar (multiIndexAbs k) ^ 2) *
          (QD.Lib.Resolvent.blockSq G x y + QD.Lib.Resolvent.blockSq G y x) ≤ θ₀ * h ^ 2 * (g₀ j y).im := by
      intro k hk0 hk y
      refine low_orders hlarge hM1 hcard hdec _ (fun x => ⟨hWnn x, (hW x).2⟩) y (hg_im y).1 ?_ ?_ hhh k hk0 hk
      · exact hsumW _ (fun x => QD.Lib.Resolvent.blockSq_nonneg G y x) _ (hward.left y)
      · exact hsumW _ (fun x => QD.Lib.Resolvent.blockSq_nonneg G x y) _ (hward.right y)
    have htw : ∀ x y : Λ, (twoRes G Gᴴ x y).re = QD.Lib.Resolvent.blockSq G x y := by
      intro x y
      rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
      rfl
    intro G' hG' k hk0 hk y
    have e1 : ∀ x, (twoRes G' G'ᴴ x y + twoRes G' G'ᴴ y x).re =
        QD.Lib.Resolvent.blockSq G x y + QD.Lib.Resolvent.blockSq G y x := by
      intro x
      rw [Complex.add_re]
      rcases hG' with rfl | hG'
      · rw [htw, htw]
      · rw [Set.mem_singleton_iff] at hG'
        subst hG'
        rw [Matrix.conjTranspose_conjTranspose, QD.Lib.twoRes_swap G Gᴴ, Matrix.transpose_apply,
          Matrix.transpose_apply, htw, htw, add_comm]
    simp only [e1]
    exact hlow k hk0 hk y
  have hb0 : 0 < QD.M4.bJump ℓin := Real.rpow_pos_of_pos hL0 _
  have hf0 : 0 < QD.M4.fJump ℓin := Real.rpow_pos_of_pos hL0 _
  have hw0 : ∀ h : ℝ, 0 < h → 0 < QD.M4.wJump ℓin h := fun h hh =>
    mul_pos (Real.rpow_pos_of_pos hL0 _) (pow_pos hh 2)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · intro G h
    obtain ⟨_, hhpos, _, htests, hU, hgpos, hlow⟩ := key j hj
    refine ⟨?_, fun G' hG' k hk0 hk y => ?_⟩
    · unfold QD.M4.JumpTests
      rw [hht]
      exact tests_mono hθ₀θ (fun _ => (hw0 h hhpos).le) hb0.le (mul_nonneg hf0.le (sq_nonneg _))
        (fun x₀ ψ hψ => (hU x₀ ψ hψ).le) htests
    · rw [hht]
      refine (hlow G' hG' k hk0 hk y).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ₀θ (sq_nonneg _)) (hgpos y).le
  · obtain ⟨hcl, hhpos, hzim, htests, hU, hgpos, hlow⟩ := key j hj
    obtain ⟨_, hd1, hd2, _, hd4⟩ := hcl
    refine ⟨g₀ j, hg₀ j hj, ?_⟩
    intro z G G₀
    have hμ₀μ : μ₀ < μ := by linarith
    have hstrict : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        M8.JumpWeightedStrict S ℓin s₀ z.im qStar (g₀ j) G' := by
      intro G' hG' _ k hk0 hk y
      rw [hht, hzim]
      refine lt_of_le_of_lt (hlow G' hG' k hk0 hk y) ?_
      set h := heightLength (1 - s₀) (M8.eta ℓ j) with hh
      set t : ℝ := (multiIndexAbs k : ℝ) / qStar with ht
      have hq0 : (0 : ℝ) < qStar := by exact_mod_cast (Nat.zero_lt_of_lt hk)
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one hq0]
        exact_mod_cast hk.le
      have hhL : h ^ 2 ≤ ℓin ^ 2 := by
        have h1 : h ≤ ℓin := by
          have h2 : h ≤ heightLength (1 - s₀) 0 := by
            rw [hh, heightLength, heightLength, add_zero, hτ]
            refine Real.rpow_le_rpow_of_nonpos hτ0 (le_add_of_nonneg_right ?_) (by norm_num)
            unfold M8.eta
            positivity
          rwa [hht] at h2
        exact pow_le_pow_left₀ hhpos.le h1 2
      have hh2 : 0 < h ^ 2 := pow_pos hhpos 2
      have h3 : h ^ 2 ≤ (ℓin ^ 2) ^ (1 - t) * (h ^ 2) ^ t := by
        have e1 : (h ^ 2) ^ (1 - t) * (h ^ 2) ^ t = h ^ 2 := by
          rw [← Real.rpow_add hh2, sub_add_cancel, Real.rpow_one]
        refine e1.symm.le.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh2.le _))
        exact Real.rpow_le_rpow hh2.le hhL (by linarith)
      have h4 : θ₀ * h ^ 2 < (3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 100 * ((ℓin ^ 2) ^ (1 - t) * (h ^ 2) ^ t) :=
        (mul_le_mul_of_nonneg_right hθ₀3 hh2.le).trans_lt
          (mul_lt_mul (by linarith) h3 hh2 (by positivity))
      exact mul_lt_mul_of_pos_right h4 (hgpos y)
    refine ⟨?_, ?_, fun x y => ?_, fun _ i => ?_, ?_, hstrict G (Or.inl rfl), hstrict Gᴴ (Or.inr rfl)⟩
    · exact lt_of_le_of_lt hd1 ((ENNReal.ofReal_lt_ofReal_iff hμ0).2 hμ₀μ)
    · exact lt_of_le_of_lt hd2 hμ₀μ
    · have e0 : G - G₀ = 0 := sub_self _
      have e1 : block (G - G₀) x y = 0 := by
        rw [e0]
        rfl
      change ‖block (G - G₀) x y‖ < _
      rw [e1, norm_zero]
      exact Real.rpow_pos_of_pos hL0 _
    · exact lt_of_le_of_lt (hd4 i) (by norm_num)
    · unfold M8.JumpTestsStrict
      rw [hht, hzim]
      exact tests_strict (hθ₀2.trans_lt (by norm_num)) (fun _ => hw0 _ hhpos) hb0
        (mul_pos hf0 (pow_pos hhpos 2)) (pow_pos hhpos 2) hU htests

end QD.M8Init
