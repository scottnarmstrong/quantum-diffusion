module

public import QD.Statements.M6.Initial
public import QD.Proofs.M9Start.Cases
public import QD.Proofs.M9Start.Scales
public import QD.Proofs.M9Start.Level
public import QD.Lib.LongRun
public import QD.Lib.InitialParams
public import QD.Lib.HeightStart
public import QD.Lib.ProfileAnti

/-!
# The clauses at a long length below the first levels

Paper: §14.3, proof of Lemma 14.4: for `M^{b b₃} ≤ L` the initial estimate of Proposition 10.3 at `L₀ = M^b` is run
forward to the time `s_L` by Proposition 11.6, on the singleton grid.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Start

/-- The clauses at one parameter for lengths `L ≥ M^{b b₃}`. -/
lemma long_slot (hI : QD.Initial.Stmt) (hLP : QD.Longprofile.Stmt) {a b cstar : ℝ} (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) : ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ β b₃ : ℝ, 10 ^ (3 : ℕ) / ν₀ < β → 26000 * 10 ^ 16 < b₃ →
    ∀ qin : ℝ, 1 ≤ qin → ∀ μ₀ : ℝ, 0 < μ₀ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, ∀ K ℓ L : ℝ, Scale M K ℓ L n →
    (M : ℝ) ^ (β * b₃) ≤ L → Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E η : ℝ, E ∈ Set.Icc a b → (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ 2 * L ^ (-10 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → ∀ Λobs : Finset (Fin 3 → ℤ),
    P {ω | ¬ Slot (walkMatrix c Λ) (cellAverage (M6.singletonGrid Λ)) Cpr qin μ₀ L Λobs ⟨E, η⟩
        (hermitianBM (walkMatrix c Λ) W (M8.startTime L).toNNReal ω)} ≤ ENNReal.ofReal (ℓ ^ (-(10 : ℝ))) := by
  obtain ⟨Cp1, hCp1, h1⟩ := hI.1 a b ha hab hb cstar hc0 hc1 1 one_pos
  obtain ⟨Cp2, -, h2⟩ := hI.2 a b ha hab hb cstar hc0 hc1
  refine ⟨max Cp1 Cp2, hCp1.trans (le_max_left _ _),
    fun Cpr hCpr ν₀ hν0 hν1 β b₃ hβ hb₃ qin hqin μ₀ hμ => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCp1.trans (le_max_left _ _)).trans hCpr
  have hCpr0 : 0 < Cpr := by linarith
  have hν16 : ν₀ ≤ 1 := hν1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  have hβν : 1000 < β * ν₀ := by
    rw [div_lt_iff₀ hν0] at hβ
    norm_num at hβ
    exact hβ
  have hβ1 : 1000 < β := hβν.trans_le (mul_le_of_le_one_right (by
    have : 0 < 10 ^ (3 : ℕ) / ν₀ := by positivity
    linarith) hν16)
  have hβ0 : 0 < β := by linarith
  have hb₃41 : 90 ≤ b₃ := le_trans (by norm_num) hb₃.le
  obtain ⟨C₂, -, h3⟩ := h1 Cpr ((le_max_left _ _).trans hCpr)
  obtain ⟨Cq, hCq, h4⟩ := h3 β hβ0 1 le_rfl
  obtain ⟨M1, h5⟩ := h4 1 one_pos
  obtain ⟨Cemp₀, h6⟩ := h2 Cpr ((le_max_right _ _).trans hCpr) ν₀ hν0 hν1 β hβ
  set Cemp : ℝ := max Cemp₀ 1 with hCemp
  obtain ⟨q₀₀, h7⟩ := QD.Lib.LongRun.long_run hLP hc0 hc1 ha hab hb hCpr1
    (show 0 < Cemp from one_pos.trans_le (le_max_right _ _))
  set q₀ : ℕ := max q₀₀ (max ⌈qin⌉₊ 4) with hq₀
  have hq₀4 : (4 : ℝ) ≤ q₀ := by
    have : 4 ≤ q₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast this
  have hq₀in : qin ≤ q₀ := by
    have : ⌈qin⌉₊ ≤ q₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil qin).trans (Nat.cast_le.2 this)
  obtain ⟨Cerr, Cfix, hCerr, hCfix, h8⟩ := h6 Cemp (le_max_left _ _) q₀ hq₀4
  obtain ⟨M2, h9⟩ := h8 1 one_pos
  obtain ⟨Cdist, C, μ₁, δ, M₁, M₀', J₀, hCdist, hC, hμ1, hδ, h10⟩ := h7 q₀ (le_max_left _ _) ν₀ hν0 hν1
  obtain ⟨M3, h11⟩ := exists_nat_of_eventually (eventually_le_radius (max (2 * Cfix) (Cfix + 1)))
  have hev : ∀ᶠ M : ℕ in atTop,
      Cerr * (M : ℝ) ^ (-(0.49 : ℝ)) ≤ min (min μ₁ (δ (1 / 4))) (μ₀ / (2 * Cdist)) ∧
      C * (M : ℝ) ^ (-(0.1 : ℝ)) ≤ μ₀ / 2 ∧ 1 * (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤ min (min (Cfix⁻¹ / 2) 1) (μ₀ / 2) ∧
      Cq * (M : ℝ) ^ (-(0.5 : ℝ)) ≤ μ₀ / 2 ∧ M₀' ≤ M ∧ J₀ ≤ M ∧ M₁ (1 / 4) ≤ M ∧ 2 ≤ M := by
    have hδ4 := hδ (1 / 4) (by norm_num)
    refine (eventually_mul_rpow_le _ (by norm_num) (lt_min (lt_min hμ1 hδ4) (by positivity))).and <|
      (eventually_mul_rpow_le _ (by norm_num) (by positivity)).and <|
      (eventually_mul_rpow_le _ (by norm_num) (lt_min (lt_min (by positivity) one_pos) (by positivity))).and <|
      (eventually_mul_rpow_le _ (by norm_num) (by positivity)).and <| ?_
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M₀')).and <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop J₀)).and <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M₁ (1 / 4)))).and <| eventually_ge_atTop 2
  obtain ⟨M4, h12⟩ := eventually_atTop.1 hev
  refine ⟨max (max M1 M2) (max M3 M4), fun M hM n K ℓ L hS hLe hlog Λ hΛ c hcl hcd E η hE hη1 hη2
    Ω mΩ P ℱ W hW Λobs => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4⟩ := hM
  have hR := h11 M hM3 L hS.le_L
  rw [max_le_iff] at hR
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := h12 M hM4
  simp only [le_min_iff] at m1 m3
  obtain ⟨⟨m1a, m1b⟩, m1c⟩ := m1
  obtain ⟨⟨m3a, m3b⟩, m3c⟩ := m3
  rw [one_mul] at m3a m3b m3c
  have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast m8
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1' : (1 : ℝ) ≤ M := by linarith
  set J : ℝ := (M : ℝ) ^ β with hJdef
  have hMJ : (M : ℝ) ≤ J := by
    conv_lhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
  have hJ2 : 2 ≤ J := hM2'.trans hMJ
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hL2 := hS.two
  have hL0 : 0 < L := by linarith
  have hJb : J ^ b₃ ≤ L := by rwa [hJdef, ← Real.rpow_mul hM0.le]
  have hpow : ∀ k : ℝ, k ≤ b₃ → J ^ k ≤ L := fun k hk =>
    (Real.rpow_le_rpow_of_exponent_le hJ1 hk).trans hJb
  have hJL : J ≤ L := by
    have := hpow 1 (by linarith)
    rwa [Real.rpow_one] at this
  have hn0 := hS.side_pos
  have hLn : L ≤ n := by
    refine hS.self_le_ell.trans (le_trans ?_ hS.le_side)
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hS.four_le_ell]) (by norm_num)
  have hJn : J ^ (90 : ℝ) ≤ n := (hpow 90 hb₃41).trans hLn
  have hη0 : 0 < η := (Real.rpow_pos_of_pos hn0 _).trans_le hη1
  have h40 : J ^ (40 : ℝ) ≤ L / 2 := by
    have h := hpow 41 (by linarith)
    have e : J ^ (41 : ℝ) = J ^ (40 : ℝ) * J := by
      conv_rhs => arg 2; rw [← Real.rpow_one J]
      rw [← Real.rpow_add hJ0]
      norm_num
    have h' : 0 ≤ J ^ (40 : ℝ) := Real.rpow_nonneg hJ0.le _
    have h2 : J ^ (40 : ℝ) * 2 ≤ L := (mul_le_mul_of_nonneg_left hJ2 h').trans (e.symm.le.trans h)
    linarith only [h2]
  have hηJ : η ≤ J ^ (-10 : ℝ) := hη2.trans (two_mul_rpow_le_of_sq hJ2 (hpow 2 (by linarith)))
  have htime : ∀ T : ℝ, 1 ≤ T → 0 ≤ timeOf T ∧ timeOf T ≤ 1 := fun T hT => by
    unfold timeOf
    exact ⟨sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)),
      sub_le_self _ (Real.rpow_nonneg (by linarith) _)⟩
  have estart : M8.startTime L = timeOf L := rfl
  set sJ : ℝ≥0 := (timeOf J).toNNReal with hsJ
  have hsJ' : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ (htime J hJ1).1
  set sL : ℝ≥0 := (M8.startTime L).toNNReal with hsL
  have hsL' : (sL : ℝ) = M8.startTime L := Real.coe_toNNReal _ (htime L (by linarith)).1
  have hsle : sJ ≤ sL := by
    rw [← NNReal.coe_le_coe, hsJ', hsL', estart]
    unfold timeOf
    exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hJ0 hJL (by norm_num)) _
  have hsF : (sL : ℝ) ≤ M7.finalTime n η := by
    rw [hsL', estart]
    unfold M7.finalTime
    rw [ite_eq_right hη0.ne']
    exact (htime L (by linarith)).2
  obtain ⟨hh1, hh2⟩ := height_bounds hL2 hη0.le hη2
  set h := heightLength (1 - M8.startTime L) η with hh
  have hh0 : 0 < h := lt_of_lt_of_le (by linarith) hh1
  have hsetup : M6.IsInitialSetup ν₀ J n M := by
    refine ⟨hJ2, hν0, hν1, hJn, ?_⟩
    have e : J ^ ν₀ = (M : ℝ) ^ (β * ν₀) := by rw [hJdef, ← Real.rpow_mul hM0.le]
    have h2M : 2 * (M : ℝ) ≤ J ^ ν₀ := by
      rw [e]
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hM1' (show (2 : ℝ) ≤ β * ν₀ by linarith))
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_right hM2' hM0.le
    refine max_le (le_trans (by linarith) h2M) (le_trans ?_ h2M)
    have h1 : (n : ℝ) + M ≤ (n + 1) * M := by
      have := mul_le_mul_of_nonneg_left hM1' hn0.le
      nlinarith only [this]
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by positivity) hM0.ne']
    have h2 : (M : ℝ) ^ (0.95 : ℝ) ≤ M := by
      conv_rhs => rw [← Real.rpow_one (M : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)
    have h3 := Real.log_le_self hM0.le
    linarith
  have hη3 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hrange : heightLength (1 - (sJ : ℝ)) η ≤ min ((M : ℝ) ^ β) (1 * n) := by
    rw [hsJ', one_mul]
    have h1 := QD.Lib.heightLength_start_le hJ0 hη0.le
    exact le_min h1 (h1.trans (hJL.trans hLn))
  have P1 := h5 M hM1 n hlog Λ hΛ c hcl hcd E hE.1 hE.2 η (Or.inr ⟨hη1, hη3⟩) Ω mΩ P ℱ W hW
  have P2 := (h9 M hM2 n hJn hlog Λ hΛ c hcl hcd Ω mΩ P ℱ W hW sJ hsJ').1 ⟨E, η⟩
    (QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη0.le hη1 hηJ) hE
  have P3 := h10 M m5 J (m6.trans hMJ) n hsetup Λ hΛ c hcl hcd E η hE (Or.inr ⟨hη0, hη1, hηJ⟩)
    (Cerr * (M : ℝ) ^ (-(0.49 : ℝ))) (mul_pos hCerr (Real.rpow_pos_of_pos hM0 _)) m1a Ω mΩ P ℱ W hW sJ sL hsJ'
    hsle hsF
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add P1 P2)) P3).trans ?_))
  · intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_union, not_or] at hnot
    obtain ⟨⟨n1, n2⟩, n3⟩ := hnot
    have A := not_not.1 n1 sJ ⟨by rw [hsJ']; exact (htime J hJ1).2, fun h => absurd h hη0.ne', hrange⟩
    have B := not_not.1 n2
    simp only [ite_eq_left hη0] at A
    obtain ⟨⟨g₀, hg₀⟩, hall₀⟩ := A
    obtain ⟨-, hinit, hcrude⟩ := B
    have hInit : QD.Lib.LongRun.Init (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J (Cerr * (M : ℝ) ^ (-(0.49 : ℝ))) E η
        (hermitianBM (walkMatrix c Λ) W sJ ω) := by
      unfold QD.Lib.LongRun.Init
      rw [ite_eq_right hη0.ne']
      norm_num at hinit ⊢
      exact hinit
    have R := not_not.1 fun hr => n3 ⟨hInit, hr⟩
    unfold QD.Lib.LongRun.Br at R
    simp only [ite_eq_left hη0] at R
    rw [hsJ'] at hg₀ hall₀ hcrude R
    rw [hsL'] at R
    obtain ⟨hex, hrun⟩ := R
    refine hω (slot_of_bounds hex fun g hg => ?_)
    have r := hrun g₀ g hg₀ hg
    have hJq : J ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos hM0 hMJ (by norm_num)
    have hJq0 : 0 < J ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hJ0 _
    have htr : ∀ x, ‖g x - scStieltjes ⟨E, η⟩‖ ≤ μ₀ := by
      intro x
      have d1 : ‖g x - g₀ x‖ ≤ J ^ (-(1 / 4 : ℝ)) := by
        rw [hg.2.1.2 x, hg₀.2.1.2 x]
        exact norm_siteTrace_sub_le _ _ x hJq0.le (r.diff x x)
      have d2 := (hall₀ g₀ hg₀).2.1 x
      have e := norm_sub_le_norm_sub_add_norm_sub (g x) (g₀ x) (scStieltjes ⟨E, η⟩)
      norm_num only at d2 m4 m3c hJq d1 e ⊢
      linarith
    have hopp : Cdist * (Cerr * (M : ℝ) ^ (-(0.49 : ℝ))) + C * J ^ (-(0.1 : ℝ)) ≤ μ₀ := by
      have e1 := mul_le_mul_of_nonneg_left m1c hCdist.le
      have e2 : Cdist * (μ₀ / (2 * Cdist)) = μ₀ / 2 := by field_simp
      have e3 : C * J ^ (-(0.1 : ℝ)) ≤ C * (M : ℝ) ^ (-(0.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM0 hMJ (by norm_num)) hC.le
      linarith
    have hq₀0 : (0 : ℝ) < q₀ := by linarith
    refine ⟨fun x => ?_, fun x y => ?_, ?_, ?_, ?_, fun i => ?_⟩
    · have c0 := (hcrude g₀ hg₀).1.2.1 x
      have hinv : (M8.radius L)⁻¹ ≤ Cfix⁻¹ - J ^ (-(1 / 4 : ℝ)) := by
        have h1 := inv_anti₀ (by positivity) hR.1
        rw [mul_inv] at h1
        linarith
      exact loewner_shift hJq0 (r.diff x x) c0.1 c0.2 hinv (by linarith [hR.2])
    · have h25 := pow_le_radius hJ1 hb₃ hJb
      have h11 : profile Cpr q₀ h x.1 y.1 ≤ profile Cpr qin L x.1 y.1 :=
        (QD.Lib.ProfileAnti.profile_anti hCpr0 hh0 (by linarith : 0 < qin) hq₀in x.1 y.1).trans
          (QD.Lib.OrbProfileTools.profile_mono_length hCpr0 (by linarith) hh0 hh2 x.1 y.1)
      have hp : 0 ≤ profile Cpr q₀ h x.1 y.1 := by
        unfold profile
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg
          (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCpr0.le hq₀0.le) hh0.le))) _)
      exact (r.far (h40.trans hh1) x y).trans
        (mul_le_mul h25 h11 hp ((Real.rpow_nonneg hJ0.le _).trans h25))
    · have o := r.opp
      unfold QD.Lib.LongRun.mc at o
      simp only [ite_eq_left hη0, QD.Lib.Semicircle.scStieltjes_conj] at o ⊢
      exact o.trans (ENNReal.ofReal_le_ofReal hopp)
    · have s := r.same
      unfold QD.Lib.LongRun.mc at s
      simp only [ite_eq_left hη0] at s
      exact s.trans hopp
    · exact QD.Lib.BoxBounds.rmsDeviation_le _ _ _ hμ.le htr
    · have d := r.disp (1 / 4) (by norm_num) m1b m7 (h40.trans hh1) i
      unfold QD.Lib.LongRun.mc at d
      simp only [ite_eq_left hη0, ← QD.Lib.Semicircle.scStieltjes_conj] at d
      exact d
  · have h0 : 0 ≤ ((n : ℝ) + M) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hD : ((n : ℝ) + M) ^ (-(1 : ℝ)) ≤ ℓ ^ (-(100 : ℝ)) := by
      refine le_trans ?_ hS.inv_side_le
      exact Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right hM0.le) (by norm_num)
    have hℓ0 : 0 < ℓ := by linarith [hS.four_le_ell]
    have hexp : Real.exp (-(J ^ (0.00003 : ℝ))) ≤ ℓ ^ (-(100 : ℝ)) := by
      rw [Real.rpow_def_of_pos hℓ0]
      refine Real.exp_le_exp.2 ?_
      have h1 : Real.log ℓ * 100 ≤ Real.log ((n : ℝ) + 1) := by
        rw [mul_comm, ← Real.log_rpow hℓ0]
        exact Real.log_le_log (Real.rpow_pos_of_pos hℓ0 _) (hS.le_side.trans (le_add_of_nonneg_right zero_le_one))
      have h2 : (M : ℝ) ^ (0.95 : ℝ) ≤ J ^ (0.00003 : ℝ) := by
        rw [hJdef, ← Real.rpow_mul hM0.le]
        refine Real.rpow_le_rpow_of_exponent_le hM1' ?_
        have e : 10 ^ (3 : ℕ) * 10 ^ (16 : ℕ) ≤ 10 ^ (3 : ℕ) / ν₀ := by
          rw [le_div_iff₀ hν0]
          have hν16' : ν₀ ≤ (10 ^ (16 : ℕ) : ℝ)⁻¹ := by
            refine hν1.trans_eq ?_
            rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast (10 : ℝ) 16]
            norm_num
          have := mul_le_mul_of_nonneg_left hν16' (show (0 : ℝ) ≤ 10 ^ (3 : ℕ) * 10 ^ (16 : ℕ) by positivity)
          refine this.trans_eq ?_
          rw [mul_inv_cancel_right₀ (by positivity)]
        norm_num at e hβ ⊢
        linarith
      linarith
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_rpow_le hS.four_le_ell (c := 3) (by norm_num)
    linarith

end QD.M9Start
