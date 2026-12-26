module

public import QD.Statements.M7.Longprofile
public import QD.Defs.M6.Initial
public import QD.Lib.Semicircle
public import QD.Lib.InitialParams
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.GridSingleton

/-!
# Library: Proposition 11.6 applied to the Brownian path from zero on the singleton grid

The path `hermitianBM S W` is a Brownian interval, and from the initial estimate of Definition 10.2 at a time `s₀ = s_J`,
Proposition 11.6 (a hypothesis) gives the branch at later times with its block changes, profile, distances, displacement
errors
and relative error (proof of Proposition 12.4, proof of Lemma 14.3, §14.3).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.Lib.LongRun

open QD.Lib.InitialParams

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch at the parameter `(E, η)`: the upper solution if `η > 0`, the positive branch if `η = 0`. -/
def Br (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E η : ℝ) (g : Λ → ℂ) : Prop :=
  if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g

/-- The semicircle value at the parameter `(E, η)`. -/
noncomputable def mc (E η : ℝ) : ℂ :=
  if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E

lemma br_iff_stability (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (g : Λ → ℂ) : Br H S s E η g ↔ M4.IsStabilityBranch H S s ⟨E, η⟩ g := by
  unfold Br M4.IsStabilityBranch
  rcases hη.lt_or_eq with h | h
  · rw [ite_eq_left h]
    exact ⟨Or.inl, fun hh => hh.elim id fun h0 => absurd h0.1 h.ne'⟩
  · rw [ite_eq_right h.symm.le.not_gt]
    exact ⟨fun hh => Or.inr ⟨h.symm, hh⟩, fun hh => hh.elim (fun h0 => absurd h0.1 h.symm.le.not_gt) And.right⟩

/-- The initial estimate at length `J` with the singleton grid at the parameter `(E, η)`. -/
def Init (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q J μ E η : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  if η = 0 then M6.InitialEstimateReal S Cpr ν₀ Cemp q J μ (M6.singletonGrid Λ) E H
  else M6.InitialEstimateUpper S Cpr ν₀ Cemp q J μ (M6.singletonGrid Λ) [⟨E, η⟩] H

/-- The clauses of Proposition 11.6 used here, for the branch solutions `g₀` at `s₀` and `g` at `s`.
-/
structure Run (S : Matrix Λ Λ ℝ) (Cpr q J s₀ s E η Cdist C μ : ℝ) (δ M₁ : ℝ → ℝ)
    (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ) : Prop where
  diff : ∀ x y, matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g - shiftedResolvent H₀ S s₀ ⟨E, η⟩ g₀) x y) ≤
    J ^ (-(1 / 4 : ℝ))
  far : J ^ (40 : ℝ) ≤ heightLength (1 - s) η → ∀ x y, matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x y) ≤
    J ^ (25 : ℝ) * profile Cpr q (heightLength (1 - s) η) x.1 y.1
  opp : distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (mc E η) (conj (mc E η)) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤
    ENNReal.ofReal (Cdist * μ + C * J ^ (-0.1 : ℝ))
  same : distSame (1 - s) η (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g))
      (walkKernel S s (mc E η) (mc E η)) ≤ Cdist * μ + C * J ^ (-0.1 : ℝ)
  disp : ∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → J ^ (40 : ℝ) ≤ heightLength (1 - s) η → ∀ i : Fin 3,
    displacementError (1 - s) η i
      (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ)
      (walkKernel S s (mc E η) (conj (mc E η))) ≤ ε
  rel : η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ * (1 - cplx S))) ∧
      relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g)
          (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤
        relError S (1 - s₀) (realT (cellAverage (M6.singletonGrid Λ)) s₀ E g₀)
          (twoRes (shiftedResolvent H₀ S s₀ ⟨E, η⟩ g₀) (shiftedResolvent H₀ S s₀ ⟨E, η⟩ g₀)ᴴ) +
          ENNReal.ofReal (C * J ^ (-0.1 : ℝ))

lemma measurable_hermitianBM {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (s : ℝ≥0) :
    Measurable[ℱ s] fun ω => hermitianBM S W s ω := by
  have hmeas : ∀ i : LatticeDirection M, Measurable[ℱ s] (W i s) := fun i => hW.2.2.2.1 i s
  let : MeasurableSpace Ω := ℱ s
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [hermitianBM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_fun_sum _ fun ι _ => ?_
  exact (Complex.measurable_ofReal.comp (hmeas ι.toLattice)).mul_const _

lemma isBrownianInterval_hermitianBM {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (s₀ s₁ : ℝ≥0) :
    IsBrownianInterval ℱ S W (fun s ω => hermitianBM S W s ω) s₀ s₁ := by
  refine ⟨measurable_hermitianBM hW S s₀, fun ω => ?_, fun s _ _ ω => ?_⟩
  · dsimp only
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  · dsimp only
    rw [QD.Lib.M6Path.hermitianBM_eq_input S W s, QD.Lib.M6Path.hermitianBM_eq_input S W s₀]
    exact QD.Lib.M6Path.input_sub S _ _

/-- Proposition 11.6 in the form used here: outside an event of probability `exp(-J^{0.00003})`, on the initial estimate
at
`s₀ = s_J` the branch exists at `s ≥ s₀` and the clauses `Run` hold. -/
theorem long_run (hLP : QD.Longprofile.Stmt) {cstar a b' : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb : b' < 2) {Cpr Cemp : ℝ} (hCpr : 1 ≤ Cpr) (hCemp : 0 < Cemp) :
    ∃ q₀₀ : ℕ, ∀ q₀ : ℕ, q₀₀ ≤ q₀ → ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ Cdist C μ₀ : ℝ, ∃ δ M₁ : ℝ → ℝ, ∃ M₀ J₀ : ℝ, 0 < Cdist ∧ 0 < C ∧ 0 < μ₀ ∧ (∀ ε, 0 < ε → 0 < δ ε) ∧
    ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E η : ℝ, E ∈ Set.Icc a b' → (η = 0 ∨ (0 < η ∧ (n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-10 : ℝ))) →
    ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ s₀ s : ℝ≥0, (s₀ : ℝ) = timeOf J → s₀ ≤ s → (s : ℝ) ≤ M7.finalTime n η →
    let S := walkMatrix c Λ
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM S W t ω
    P {ω | Init S Cpr ν₀ Cemp q₀ J μ E η (H s₀ ω) ∧
        ¬ ((∃ g, Br (H s ω) S s E η g) ∧ ∀ g₀ g, Br (H s₀ ω) S s₀ E η g₀ → Br (H s ω) S s E η g →
          Run S Cpr q₀ J s₀ s E η Cdist C μ δ M₁ (H s₀ ω) (H s ω) g₀ g)} ≤
      ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, hCdist, qs0, h1⟩ := hLP cstar hc0 hc1 a b' ha hab hb Cpr hCpr 1 one_pos Cemp hCemp
  set qStar : ℕ := max qs0 (10 ^ 15) with hqS
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar := by
    have h : ((10 ^ 15 : ℕ) : ℝ) ≤ qStar := Nat.cast_le.2 (le_max_right _ _)
    push_cast at h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num
  obtain ⟨Cd0, h2⟩ := h1 qStar (le_max_left _ _) hq8
  set Cd : ℝ := max Cd0 100 with hCd
  refine ⟨max (10 ^ 13 * (qStar + 1) + 1) (max 4 qStar), fun q₀ hq₀ ν₀ hν0 hν1 => ?_⟩
  have hq13 : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ := by
    have h : 10 ^ 13 * (qStar + 1) < q₀ := Nat.lt_of_succ_le ((le_max_left _ _).trans hq₀)
    exact_mod_cast h
  have hq4 : 4 ≤ q₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hq₀
  have hqq : qStar ≤ q₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hq₀
  obtain ⟨μ₀, hμ0, -, Cfam0, h3⟩ := h2 Cd (le_max_left _ _) (le_max_right _ _) q₀ hq13
  set Cfam : ℝ := max Cd (Cfam0 q₀) with hCfam
  have hfur : ∀ F ∈ [(q₀, Cfam)], qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam0 F.1 ≤ F.2 := by
    intro F hF
    rw [List.mem_singleton.1 hF]
    exact ⟨hqq, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, hC, δ, M₁, hδ, h4⟩ := h3 [(q₀, Cfam)] hfur ν₀ hν0 hν1
  obtain ⟨M₀, J₀, h5⟩ := h4 q₀ (by omega) q₀ Cfam (List.mem_singleton_self _) (by omega)
  refine ⟨Cdist, C, μ₀, δ, M₁, M₀, J₀, hCdist, hC, hμ0, hδ, ?_⟩
  intro M hM J hJ n hn Λ hΛ c hcl hcd E η hE hη μ hμ hμμ Ω mΩ P ℱ W hW s₀ s hs₀ hss hsF S H
  obtain ⟨hJ2, -, -, hJn, -⟩ := id hn
  have hJ0 : 0 < J := by linarith
  have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hJ0 _).trans_le hJn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.cast_pos.1 hn0
  have hne : Nonempty Λ := by
    have hn' : 0 < n := Nat.cast_pos.1 hn0
    obtain ⟨a₀, rfl⟩ := hΛ
    refine ⟨⟨fun i => a₀ i + 1, ?_⟩⟩
    exact Finset.left_mem_Icc.2 fun i => by simpa using Int.add_le_add_left (Int.ofNat_le.2 hn') (a₀ i)
  have hη0 : 0 ≤ η := hη.elim (fun h => h.ge) fun h => h.1.le
  have hfin : 0 ≤ M7.finalTime n η := by
    unfold M7.finalTime
    split_ifs
    · exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
    · exact zero_le_one
  set sF : ℝ≥0 := ⟨M7.finalTime n η, hfin⟩ with hsFdef
  have hssF : s ≤ sF := NNReal.coe_le_coe.1 hsF
  have hpos : 0 < 1 - (s : ℝ) + η := by
    unfold M7.finalTime at hsF
    split_ifs at hsF with h0
    · have := Real.rpow_pos_of_pos hn0 (-2 : ℝ)
      linarith
    · linarith [lt_of_le_of_ne hη0 (Ne.symm h0)]
  have hdiam : (M3.gridDiameter (M6.singletonGrid Λ) : ℝ) ≤ 1 * J := by
    rw [Lib.GridSingleton.gridDiameter_singletonGrid, Nat.cast_zero]
    linarith
  have hU : (η = 0 ∧ ∃ E' : ℝ, [(⟨E, η⟩ : ℂ)] = [(E' : ℂ)]) ∨
      (0 < η ∧ M6.IsInitialParams J n [⟨E, η⟩] ∧ ∀ z ∈ [(⟨E, η⟩ : ℂ)], z.im = η) := by
    rcases hη with h | ⟨h, hl, hu⟩
    · refine Or.inl ⟨h, E, ?_⟩
      rw [h]
      rfl
    · refine Or.inr ⟨h, isInitialParams_singleton (by linarith) h.le hl hu, fun z hz => ?_⟩
      rw [List.mem_singleton.1 hz]
  have hre : ∀ z ∈ [(⟨E, η⟩ : ℂ)], z.re ∈ Set.Icc a b' := by
    intro z hz
    rw [List.mem_singleton.1 hz]
    exact hE
  have hrange : ∀ ω, IsRangeOne (H s₀ ω) := fun ω => QD.Lib.RangeOne.isRangeOne_sum_direction S _
  have := hW.1
  have hmain := h5 M hM J hJ n hn Λ hΛ c hcl hcd (M6.singletonGrid Λ) hdiam η [⟨E, η⟩] hU hre μ hμ hμμ Ω mΩ P ℱ W hW
    s₀ sF hs₀ rfl H (isBrownianInterval_hermitianBM hW S s₀ sF) hrange s₀ le_rfl (hss.trans hssF) Set.univ
    MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hInit, hnot⟩
  refine ⟨?_, fun hG => hnot ?_⟩
  · unfold Init at hInit
    dsimp only [Set.mem_ofPred_eq]
    split_ifs at hInit ⊢ with h0
    · refine ⟨E, ?_, hInit⟩
      rw [h0]
      rfl
    · exact hInit
  obtain ⟨⟨hex, -, hchange, hall⟩, -, hblock⟩ := hG
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  have hbr : ∀ (t : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), Br A S t E η g →
      ∀ z ∈ [(⟨E, η⟩ : ℂ)], M4.IsStabilityBranch A S t z g := by
    intro t A g hg z hz'
    rw [List.mem_singleton.1 hz']
    exact (br_iff_stability A S t E hη0 g).1 hg
  refine ⟨?_, fun g₀ g hg₀ hg => ?_⟩
  · obtain ⟨g, hg⟩ := hex s hss hssF _ hz
    exact ⟨g, (br_iff_stability _ S _ E hη0 g).2 hg⟩
  have hchg := hchange s₀ s le_rfl hss hssF (fun _ => g₀) (fun _ => g) (hbr _ _ g₀ hg₀) (hbr _ _ g hg) _ hz
  have hblk := hblock s₀ s le_rfl hss hssF (fun _ => g₀) (fun _ => g) (hbr _ _ g₀ hg₀) (hbr _ _ g hg) _ hz
  obtain ⟨hdist, -, hreal, -, hsmall, -, -⟩ :=
    hall s hss hssF (fun _ => g₀) (fun _ => g) (fun _ => g₀) (hbr _ _ g₀ hg₀) (hbr _ _ g hg) (hbr _ _ g₀ hg₀)
  obtain ⟨hopp, hsame⟩ := hdist _ hz _ hz
  have hmc : (if 0 < η then scStieltjes (conj (⟨E, η⟩ : ℂ)) else conj (mscBoundary E)) = conj (mc E η) := by
    unfold mc
    split_ifs
    · exact QD.Lib.Semicircle.scStieltjes_conj _
    · rfl
  change distFromWalk S _ s _ _ (mc E η) (if 0 < η then _ else _) _ _ _ ≤ _ at hopp
  rw [hmc] at hopp
  have hratio : heightLength (1 - s₀) η / heightLength (1 - s) η ≤ 1 := by
    have hle : (s₀ : ℝ) ≤ s := NNReal.coe_le_coe.2 hss
    have hh : heightLength (1 - s₀) η ≤ heightLength (1 - s) η :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
    exact div_le_one_of_le₀ hh (Real.rpow_nonneg hpos.le _)
  have hratio0 : 0 ≤ heightLength (1 - s₀) η / heightLength (1 - s) η := by
    have hle : (s₀ : ℝ) ≤ s := NNReal.coe_le_coe.2 hss
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hpos.le _)
  refine ⟨fun x y => (hchg x y).2, fun h40 x y => (hblk x y).2.2 h40, hopp, ?_, ?_, fun h0 => ?_⟩
  · refine hsame.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hCdist.le (pow_le_one₀ hratio0 hratio)) hμ.le
  · intro ε hε h1' h2' h3' i
    have h := hsmall ε hε h1' h2' h3' _ hz i
    change displacementError _ _ _ _ (walkKernel S s (mc E η) (if 0 < η then _ else _)) ≤ _ at h
    rwa [hmc] at h
  · have hzE : (⟨E, η⟩ : ℂ) = (E : ℂ) := by
      rw [h0]
      rfl
    obtain ⟨-, hunit, -, hrel⟩ := hreal h0 E (by rw [hzE])
    rw [hzE]
    exact ⟨hunit, hrel⟩

end QD.Lib.LongRun
