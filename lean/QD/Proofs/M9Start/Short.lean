module

public import QD.Statements.M6.Initial
public import QD.Statements.M6.Short
public import QD.Proofs.M9Start.Cases
public import QD.Proofs.M9Start.Scales
public import QD.Lib.SqProfileSum
public import QD.Lib.ProfileAnti
public import QD.Lib.Semicircle

/-!
# The clauses at a length below a fixed power of `M`

Paper: §14.3, proof of Lemma 14.4: for `L ≤ M^e` the bounds come from Proposition 10.3 at the time `s_L` itself, with the
diagonal bounds (10.3) of Proposition 10.1, on the singleton grid.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Start

/-- The clauses at one parameter for lengths `L ≤ M^e`. -/
lemma short_slot (hI : QD.Initial.Stmt) (hSh : QD.Short.Stmt) {a b cstar : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) : ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∀ e : ℝ, 0 < e →
    ∀ qin : ℝ, 1 ≤ qin → ∀ μ₀ : ℝ, 0 < μ₀ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, ∀ K ℓ L : ℝ, Scale M K ℓ L n →
    L ≤ (M : ℝ) ^ e → Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E η : ℝ, E ∈ Set.Icc a b → (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ 2 * L ^ (-10 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → ∀ Λobs : Finset (Fin 3 → ℤ),
    P {ω | ¬ Slot (walkMatrix c Λ) (cellAverage (M6.singletonGrid Λ)) Cpr qin μ₀ L Λobs ⟨E, η⟩
        (hermitianBM (walkMatrix c Λ) W (M8.startTime L).toNNReal ω)} ≤ ENNReal.ofReal (ℓ ^ (-(10 : ℝ))) := by
  obtain ⟨Cp1, hCp1, h1⟩ := hI.1 a b ha hab hb cstar hc0 hc1 1 one_pos
  obtain ⟨Cp2, -, h2⟩ := hSh a b ha hab hb cstar hc0 hc1 1 one_pos
  refine ⟨max Cp1 Cp2, hCp1.trans (le_max_left _ _), fun Cpr hCpr e he qin hqin μ₀ hμ => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCp1.trans (le_max_left _ _)).trans hCpr
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨C₂, -, h3⟩ := h1 Cpr ((le_max_left _ _).trans hCpr)
  obtain ⟨c₁, C₁, L₀, hc₁, -, -, h4⟩ := h2 Cpr ((le_max_right _ _).trans hCpr)
  set q : ℝ := max qin 3 with hq
  have hq3 : 3 ≤ q := le_max_right _ _
  have hqq : qin ≤ q := le_max_left _ _
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨Cq, hCq, h5⟩ := h3 e he q hq1
  obtain ⟨M1, h6⟩ := h5 1 one_pos
  obtain ⟨Cq', -, h7⟩ := h4 e he q hq1
  obtain ⟨M2, h8⟩ := h7 1 one_pos
  obtain ⟨M3, h9⟩ := exists_nat_of_eventually
    ((eventually_ge_atTop L₀).and (eventually_le_radius (max (max Cq C₁) c₁⁻¹)))
  have hev : ∀ᶠ M : ℕ in atTop, Cq * (M : ℝ) ^ (-(0.5 : ℝ)) ≤ μ₀ ∧ 1 * (M : ℝ) ^ (-(0.49 : ℝ)) ≤ μ₀ ∧
      (54 * (Cpr * q) ^ 2 * Cq) * (M : ℝ) ^ (-(0.5 : ℝ)) ≤ μ₀ ∧ 1 * (M : ℝ) ^ (-(0.47 : ℝ)) ≤ 1 / 4 :=
    (eventually_mul_rpow_le _ (by norm_num) hμ).and <| (eventually_mul_rpow_le _ (by norm_num) hμ).and <|
      (eventually_mul_rpow_le _ (by norm_num) hμ).and <| eventually_mul_rpow_le _ (by norm_num) (by norm_num)
  obtain ⟨M4, h10⟩ := eventually_atTop.1 hev
  refine ⟨max (max M1 M2) (max M3 M4), fun M hM n K ℓ L hS hLe hlog Λ hΛ c hcl hcd E η hE hη1 hη2
    Ω mΩ P ℱ W hW Λobs => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4⟩ := hM
  obtain ⟨hL0', hR⟩ := h9 M hM3 L hS.le_L
  simp only [max_le_iff] at hR
  obtain ⟨⟨hRq, hRC⟩, hRc⟩ := hR
  obtain ⟨m1, m2, m3, m4⟩ := h10 M hM4
  rw [one_mul] at m2 m4
  have hL2 := hS.two
  have hL0 : 0 < L := by linarith
  have hn0 := hS.side_pos
  have hη0 : 0 < η := (Real.rpow_pos_of_pos hn0 _).trans_le hη1
  have hη3 : η ≤ 1 := by
    refine hη2.trans ((two_mul_rpow_le hL2).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)))
  have hs0 : 0 ≤ M8.startTime L := by
    unfold M8.startTime
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hs1 : M8.startTime L ≤ 1 := by
    unfold M8.startTime
    exact sub_le_self _ (Real.rpow_nonneg hL0.le _)
  set sL : ℝ≥0 := (M8.startTime L).toNNReal with hsL
  have hsL' : (sL : ℝ) = M8.startTime L := Real.coe_toNNReal _ hs0
  obtain ⟨hh1, hh2⟩ := height_bounds hL2 hη0.le hη2
  set h := heightLength (1 - M8.startTime L) η with hh
  have hh0 : 0 < h := lt_of_lt_of_le (by linarith) hh1
  have hLn : L ≤ n := by
    refine hS.self_le_ell.trans (le_trans ?_ hS.le_side)
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hS.four_le_ell]) (by norm_num)
  have hrange : heightLength (1 - (sL : ℝ)) η ≤ min ((M : ℝ) ^ e) (1 * n) := by
    rw [hsL', one_mul]
    exact le_min (hh2.trans hLe) (hh2.trans hLn)
  have P1 := h6 M hM1 n hlog Λ hΛ c hcl hcd E hE.1 hE.2 η (Or.inr ⟨hη1, hη3⟩) Ω mΩ P ℱ W hW
  have P2 := (h8 M hM2 n hlog Λ hΛ c hcl hcd E hE.1 hE.2 η (Or.inr ⟨hη1, hη3⟩) Ω mΩ P ℱ W hW).2 L hL0' sL
    (hsL'.trans rfl) hη2 hrange
  have hsub := measure_union_le (μ := P)
  refine (measure_mono ?_).trans ((hsub _ _).trans ((add_le_add P1 P2).trans ?_))
  · intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨n1, n2⟩ := hnot
    have A := not_not.1 n1 sL ⟨by rw [hsL']; exact hs1, fun h => absurd h hη0.ne', hrange⟩
    have B := not_not.1 n2
    simp only [ite_eq_left hη0] at A B
    rw [hsL'] at A B
    obtain ⟨hex, hall⟩ := A
    refine hω (slot_of_bounds hex fun g hg => ?_)
    obtain ⟨a1, a2, a3, -, -, a6, a7, -⟩ := hall g hg
    have a8 := B g hg
    simp only [QD.Lib.Semicircle.scStieltjes_conj]
    refine ⟨fun x => ?_, fun x y => ?_, a3.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_, fun i => (a7 i).trans ?_⟩
    · obtain ⟨b1, b2, -⟩ := a8 x
      have hR0 : 0 < M8.radius L := (inv_pos.2 hc₁).trans_le hRc
      have hinv : (M8.radius L)⁻¹ ≤ c₁ := by
        have := inv_anti₀ (inv_pos.2 hc₁) hRc
        rwa [inv_inv] at this
      have hnn : ∀ t : ℝ, 0 ≤ t → (((t : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun t ht =>
        Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 ht)
      constructor
      · have h := b1.add (hnn _ (sub_nonneg.2 hinv))
        refine (congrArg Matrix.PosSemidef ?_).mp h
        push_cast
        module
      · have h := b2.add (hnn _ (sub_nonneg.2 hRC))
        refine (congrArg Matrix.PosSemidef ?_).mp h
        push_cast
        module
    · have hp : ∀ r J : ℝ, 0 < r → 0 < J → 0 ≤ profile Cpr r J x.1 y.1 := fun r J hr hJ => by
        unfold profile
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg
          (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCpr0.le hr.le) hJ.le))) _)
      have hqin0 : 0 < qin := by linarith
      have h11 : profile Cpr q h x.1 y.1 ≤ profile Cpr qin L x.1 y.1 :=
        (QD.Lib.ProfileAnti.profile_anti hCpr0 hh0 hqin0 hqq x.1 y.1).trans
          (QD.Lib.OrbProfileTools.profile_mono_length hCpr0 hqin0 hh0 hh2 x.1 y.1)
      exact (a1 x y).trans (mul_le_mul hRq h11 (hp q h (by linarith) hh0) (hCq.le.trans hRq))
    · norm_num at m2 ⊢
      exact m2
    · have hA : 0 ≤ Cq * (M : ℝ) ^ (-(0.5 : ℝ)) := mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h12 : 1 ≤ Cpr * q * h := by
        have h13 : 1 ≤ Cpr * q := one_le_mul_of_one_le_of_one_le hCpr1 hq1
        exact one_le_mul_of_one_le_of_one_le h13 (le_trans (by linarith) hh1)
      have h14 : 0 < 1 - M8.startTime L + η := by
        have : 0 ≤ 1 - M8.startTime L := by linarith
        linarith
      refine (QD.Lib.SqProfileSum.distSame_le_of_sqProfile h14 h12 hq3 hA _ _ fun x y => ?_).trans ?_
      · refine (a6 x y).trans_eq ?_
        norm_num
      · refine le_of_eq_of_le ?_ m3
        ring
    · refine QD.Lib.BoxBounds.rmsDeviation_le _ _ _ hμ.le fun x => (a2 x).trans ?_
      norm_num at m1 ⊢
      exact m1
    · norm_num at m4 ⊢
      exact m4
  · have hD : (((n : ℝ) + M) ^ (-(1 : ℝ))) ≤ ℓ ^ (-(100 : ℝ)) := by
      refine le_trans ?_ hS.inv_side_le
      exact Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
    have h0 : 0 ≤ ((n : ℝ) + M) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_rpow_le hS.four_le_ell (c := 2) (by norm_num)
    linarith

end QD.M9Start
