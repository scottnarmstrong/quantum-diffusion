module

public import QD.Statements.M1.M1Walk
public import QD.Defs.M6.Stopping
public import QD.Proofs.M6DistanceClaim.Shell
public import QD.Proofs.M6DistanceClaim.Displace
public import QD.Lib.Box
public import QD.Lib.Resolvent
public import QD.Lib.HeightLength
public import QD.Lib.Semicircle
public import QD.Lib.SpecGapConj
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `M6DistanceClaim`: the displacement errors up to the stopping time

From the stopping bounds at one time: `‖X⁺ - K⁺‖ ≤ M^{-0.49} h²` (the distance), `(X⁺)_{xy} ≤ C_pos f(x,y)` with real
nonnegative entries, the moments of `K⁺` (Lemma 5.5 with `m = 10000`), shell summation and (6.14) give each displacement
error at most `C_q M^{-0.4802} ≤ M^{-0.47}` (§10.4).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

/-- The rows of the displaced profile of order `q ≥ 10003`. -/
lemma profile_row_sum {Cpr q h : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 10003 ≤ q) (Λ : Finset (Fin 3 → ℤ))
    (x : Fin 3 → ℤ) :
    ∑ y : Λ, (supDist x y.1 : ℝ) ^ 10000 * M6.sqProfile Cpr q h x y.1 ≤ 54 * (Cpr * q * h) ^ 10002 := by
  rw [Finset.sum_coe_sort Λ (fun y => (supDist x y : ℝ) ^ 10000 * M6.sqProfile Cpr q h x y)]
  exact sum_displaced_profile 10000 hL (by norm_num; linarith) Λ x

/-- The columns of the displaced profile of order `q ≥ 10003`. -/
lemma profile_col_sum {Cpr q h : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 10003 ≤ q) (Λ : Finset (Fin 3 → ℤ))
    (y : Fin 3 → ℤ) :
    ∑ x : Λ, (supDist x.1 y : ℝ) ^ 10000 * M6.sqProfile Cpr q h x.1 y ≤ 54 * (Cpr * q * h) ^ 10002 := by
  have e : ∀ x : Fin 3 → ℤ, (supDist x y : ℝ) ^ 10000 * M6.sqProfile Cpr q h x y =
      (supDist y x : ℝ) ^ 10000 * M6.sqProfile Cpr q h y x := fun x => by
    rw [M6.sqProfile, M6.sqProfile, QD.Lib.SupDist.supDist_comm x y]
  simp only [e]
  exact profile_row_sum hL hq Λ y

/-- The moments of order `10000` of the walk resolvent `K_s(z, z̄)` on a cube (Lemma 5.5). -/
lemma walk_moments (hW : QD.M1Walk.Stmt) {a b' cstar A : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb : b' < 2)
    (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12) (hA : 0 < A) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
      ∀ E η s : ℝ, a ≤ E → E ≤ b' → 0 ≤ η → η ≤ 1 → 0 ≤ s → s ≤ 1 → 0 < 1 - s + η →
      heightLength (1 - s) η ≤ A * n →
      (∀ x : Λ, ∑ y, (supDist x.1 y.1 : ℝ) ^ 10000 *
          ‖walkKernel (walkMatrix cd Λ) s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
            (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) x y‖ ≤
        CK * heightLength (1 - s) η ^ 10002) ∧
      (∀ y : Λ, ∑ x, (supDist x.1 y.1 : ℝ) ^ 10000 *
          ‖walkKernel (walkMatrix cd Λ) s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
            (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) x y‖ ≤
        CK * heightLength (1 - s) η ^ 10002) := by
  obtain ⟨C, c, -, -, Cm, hw⟩ := hW cstar hc hc' a b' ha hab hb 1 le_rfl A hA
  refine ⟨max (Cm 10000) 0, le_max_right _ _, ?_⟩
  intro Λ n hcube cd hcd hdeg E η s haE hEb hη0 hη1 hs0 hs1 hpos hhn
  obtain ⟨a0, rfl⟩ := hcube
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hemp : ∀ x : cube a0 n, False := fun x => by
      have hx := (QD.Lib.Box.mem_box_iff _ _ _).1 x.2 0
      subst hn
      simp only [Nat.cast_zero, add_zero] at hx
      omega
    exact ⟨fun x => (hemp x).elim, fun x => (hemp x).elim⟩
  have hwk := (hw (cube a0 n) (fun i => a0 i + 1) (fun i => a0 i + n) n
    (fun i => by simp only; omega) rfl (fun i => by simp only [boxSide]; omega)
    (fun i => by simp only [boxSide]; push_cast; linarith) cd hcd hdeg).2.2.2.2
    E E η ⟨haE, hEb⟩ ⟨haE, hEb⟩ hη0 hη1 true false s hs0 hs1 hpos
  simp only [↓reduceIte, Bool.false_eq_true] at hwk
  obtain ⟨-, -, -, hmom⟩ := hwk hhn
  have hm2 : (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) =
      conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) := by
    split_ifs
    · rw [← QD.Lib.Semicircle.scStieltjes_conj]
      rfl
    · rfl
  rw [hm2] at hmom
  obtain ⟨hr, hc⟩ := hmom 10000 (by norm_num)
  set h := heightLength (1 - s) η with hhdef
  have hhpos : 0 < h := Real.rpow_pos_of_pos hpos _
  have key : ∀ d k : ℝ, d ^ 10000 * k = h ^ 10000 * ((d / h) ^ (10000 : ℝ) * k) := by
    intro d k
    rw [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    field_simp
  have fin : ∀ T : ℝ, T ≤ Cm 10000 * h ^ 2 → h ^ 10000 * T ≤ max (Cm 10000) 0 * h ^ 10002 := by
    intro T hT
    calc h ^ 10000 * T ≤ h ^ 10000 * (Cm 10000 * h ^ 2) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = Cm 10000 * h ^ 10002 := by ring
      _ ≤ max (Cm 10000) 0 * h ^ 10002 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [Finset.sum_congr rfl fun y _ => key _ _, ← Finset.mul_sum]
    exact fin _ (hr x)
  · rw [Finset.sum_congr rfl fun x _ => key _ _, ← Finset.mul_sum]
    exact fin _ (hc y)

/-- From some `M₀` on, `K M^{-0.4802} ≤ M^{-0.47}`. -/
lemma exists_M0 (K : ℝ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → K * (M : ℝ) ^ (-0.4802 : ℝ) ≤ (M : ℝ) ^ (-0.47 : ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0102)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 ((ht.eventually_ge_atTop K).and (Filter.eventually_ge_atTop 1))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨hK, h1⟩ := hM₀ M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have e : (M : ℝ) ^ (-0.47 : ℝ) = (M : ℝ) ^ (0.0102 : ℝ) * (M : ℝ) ^ (-0.4802 : ℝ) := by
    rw [← Real.rpow_add hMpos]
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hMpos.le _)

/-- The distance from the walk bounds `‖X - K⁺‖ ≤ ε h²` (its second term, `(τ + η)‖X - K⁺‖`). -/
lemma norm_sub_le_of_distFromWalk {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) {s E η ε : ℝ}
    (hη0 : 0 ≤ η) (hpos : 0 < 1 - s + η) (hε0 : 0 ≤ ε) (m : ℂ) (g₁ g₂ : Λ → ℂ) (X : Matrix Λ Λ ℂ)
    (hd : distFromWalk S 𝒬 s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) g₁ g₂ X ≤ ENNReal.ofReal ε) :
    ‖X - walkKernel S s m (conj m)‖ ≤ ε * heightLength (1 - s) η ^ 2 := by
  unfold distFromWalk distOpp at hd
  have h1 := (le_add_self.trans le_self_add).trans hd
  rw [ENNReal.ofReal_le_ofReal_iff hε0, QD.Lib.SpecGapConj.specGap_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hη0] at h1
  rw [QD.Lib.HeightLength.heightLength_sq hpos, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h1

/-- The entries of `𝒳(G, G^*)` are real and nonnegative, so a bound on their real parts bounds their norms. -/
lemma norm_twoRes_conj_le {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {r : Λ → Λ → ℝ}
    (h : ∀ x y, (twoRes G Gᴴ x y).re ≤ r x y) (x y : Λ) : ‖twoRes G Gᴴ x y‖ ≤ r x y := by
  have hx := h x y
  rw [QD.Lib.Resolvent.twoRes_conjTranspose G x y] at hx ⊢
  rw [Complex.ofReal_re] at hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  exact hx

/-- The weighted rows and columns of `X - K` from `|X_{xy}| ≤ C_pos f(x,y)`, shell summation and the moments of `K`. -/
lemma weighted_sums {Λ : Finset (Fin 3 → ℤ)} {Cpr q Cpos CK h : ℝ} (hCpos : 0 ≤ Cpos) (hL : 1 ≤ Cpr * q * h)
    (hq : 10003 ≤ q) (X K : Matrix Λ Λ ℂ) (hX : ∀ x y, ‖X x y‖ ≤ Cpos * M6.sqProfile Cpr q h x.1 y.1)
    (hKr : ∀ x, ∑ y, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖K x y‖ ≤ CK * h ^ 10002)
    (hKc : ∀ y, ∑ x, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖K x y‖ ≤ CK * h ^ 10002) :
    (∀ x, ∑ y, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖ ≤ (Cpos * (54 * (Cpr * q) ^ 10002) + CK) * h ^ 10002) ∧
    (∀ y, ∑ x, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖ ≤ (Cpos * (54 * (Cpr * q) ^ 10002) + CK) * h ^ 10002) := by
  have hterm : ∀ x y, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖ ≤
      Cpos * ((supDist x.1 y.1 : ℝ) ^ 10000 * M6.sqProfile Cpr q h x.1 y.1) +
        (supDist x.1 y.1 : ℝ) ^ 10000 * ‖K x y‖ := by
    intro x y
    have hd : (0 : ℝ) ≤ (supDist x.1 y.1 : ℝ) ^ 10000 := by positivity
    calc (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖
        ≤ (supDist x.1 y.1 : ℝ) ^ 10000 * (Cpos * M6.sqProfile Cpr q h x.1 y.1 + ‖K x y‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left (hX x y) _)) hd
      _ = _ := by ring
  have e : (Cpos * (54 * (Cpr * q) ^ 10002) + CK) * h ^ 10002 =
      Cpos * (54 * (Cpr * q * h) ^ 10002) + CK * h ^ 10002 := by ring
  rw [e]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine (Finset.sum_le_sum fun y _ => hterm x y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (profile_row_sum hL hq Λ x.1) hCpos) (hKr x)
  · refine (Finset.sum_le_sum fun x _ => hterm x y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (profile_col_sum hL hq Λ y.1) hCpos) (hKc y)

/-- `1 ≤ C_pr q h` once `C_pr ≥ 1`, `q ≥ 10003` and `τ + η ≤ 2`. -/
lemma one_le_Cpr_q_h {Cpr q s η : ℝ} (hCpr : 1 ≤ Cpr) (hq : 10003 ≤ q) (hs0 : 0 ≤ s) (hη1 : η ≤ 1)
    (hpos : 0 < 1 - s + η) : 1 ≤ Cpr * q * heightLength (1 - s) η := by
  have hh2 := QD.Lib.HeightLength.heightLength_sq hpos
  have hhpos : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hpos _
  have hhalf : 1 / 2 ≤ heightLength (1 - s) η := by
    have : (2 : ℝ)⁻¹ ≤ heightLength (1 - s) η ^ 2 := by rw [hh2]; exact inv_anti₀ hpos (by linarith)
    nlinarith
  have : 10003 ≤ Cpr * q := by nlinarith
  nlinarith

/-- `C (M^{-0.49})^{49/50} B^{1/50} ≤ M^{-0.47}` from `M₀` on. -/
lemma final_le {CI B : ℝ} {M₀ : ℕ} (hM₀ : ∀ M : ℕ, M₀ ≤ M →
      CI * B ^ (1 / 50 : ℝ) * (M : ℝ) ^ (-0.4802 : ℝ) ≤ (M : ℝ) ^ (-0.47 : ℝ)) {M : ℕ} (hM : M₀ ≤ M) :
    CI * ((M : ℝ) ^ (-0.49 : ℝ)) ^ (49 / 50 : ℝ) * B ^ (1 / 50 : ℝ) ≤ (M : ℝ) ^ (-0.47 : ℝ) := by
  have e : ((M : ℝ) ^ (-0.49 : ℝ)) ^ (49 / 50 : ℝ) = (M : ℝ) ^ (-0.4802 : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [e, mul_right_comm]
  exact hM₀ M hM

/-- The displacement errors from the stopping bounds at one time (§10.4). -/
theorem displacement_core (hW : QD.M1Walk.Stmt) (hI : QD.M2Interp.Stmt) {a b' cstar A : ℝ} (ha : -2 < a)
    (hab : a ≤ b') (hb : b' < 2) (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12) (hA : 0 < A)
    {Cpr CH Cpos Cmom Cop q : ℝ} (hCpr : 1 ≤ Cpr) (hCpos : 0 ≤ Cpos) (hq : 10003 ≤ q) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
      ∀ E η s : ℝ, a ≤ E → E ≤ b' → 0 ≤ η → η ≤ 1 → 0 ≤ s → s ≤ 1 → 0 < 1 - s + η →
      heightLength (1 - s) η ≤ A * n →
      ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      M6.StoppingBounds (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop s η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) H' g →
      ∀ i : Fin 3, displacementError (1 - s) η i
        (twoRes (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, η⟩ g)
          (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, η⟩ g)ᴴ)
        (walkKernel (walkMatrix cd Λ) s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E))) ≤ (M : ℝ) ^ (-0.47 : ℝ) := by
  obtain ⟨CI, -, hdisp⟩ := displacementError_le hI
  obtain ⟨CK, hCK, hmom⟩ := walk_moments hW ha hab hb hc hc' hA
  have hB : 0 ≤ Cpos * (54 * (Cpr * q) ^ 10002) + CK := by
    have : 0 ≤ Cpr * q := by nlinarith
    positivity
  obtain ⟨M₀, hM₀⟩ := exists_M0 (CI * (Cpos * (54 * (Cpr * q) ^ 10002) + CK) ^ (1 / 50 : ℝ))
  refine ⟨M₀, fun M hM Λ n hcube cd hcd hdeg E η s haE hEb hη0 hη1 hs0 hs1 hpos hhn H' g hSB i => ?_⟩
  obtain ⟨-, hdist, -, -, -, hXpos, -⟩ := hSB
  obtain ⟨hKr, hKc⟩ := hmom Λ n hcube cd hcd hdeg E η s haE hEb hη0 hη1 hs0 hs1 hpos hhn
  have hε0 : 0 ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hXK := norm_sub_le_of_distFromWalk _ _ hη0 hpos hε0 _ _ _ _ hdist
  obtain ⟨hrow, hcol⟩ := weighted_sums hCpos (one_le_Cpr_q_h hCpr hq hs0 hη1 hpos) hq _ _
    (norm_twoRes_conj_le _ hXpos) hKr hKc
  exact (hdisp Λ (1 - s) η _ _ _ _ hpos hε0 hB hXK hrow hcol i).trans (final_le hM₀ hM)

end QD.M6DistanceClaim
