module

public import QD.Proofs.M9Locality.Closed
public import QD.Proofs.M9Locality.Assemble
public import QD.Proofs.M9Locality.Estimates

/-!
# Lemma 14.10: the range of the changes and one step of the path

The two cases of the range of the resolvents (proof of Lemma 14.10), the radius which the changes fit in
 and the differences of the four quantities over one step of the mesh.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A branch with the bounds of the statement is a `Good` branch. -/
lemma good_of_singleB {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {s N Cf B R e : ℝ}
    {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop} {z κ vs : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hH : H.IsHermitian) (hN : 0 < N) (hNB : N ≤ B)
    {Cfac : ℝ} (hC : Cfac ≤ Cf) (hCB : Cf ≤ B) (h : SingleB S 𝒬 s N Cfac E z κ vs H g)
    (hband : IsUnit (shiftedArg H S s z g) → E H (shiftedResolvent H S s z g) →
      Band (fun p : Λ × Fin M => p.1.1) R e (shiftedResolvent H S s z g)) :
    Good S s B Cf R e H z g := by
  obtain ⟨hb, -, hG, him, ⟨⟨-, -, -, -⟩, hXr, hur, hir⟩, hE⟩ := h
  have hsol : SolvesShifted H S s z g := by
    rcases hb with ⟨-, h, -⟩ | ⟨hz, -, h, -⟩
    · exact h
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
      rwa [← e] at h
  refine ⟨⟨hH, hsol.1, hsol.2, hG.trans hNB, fun x => ?_, hur, hir.trans (hC.trans hCB)⟩, hXr.trans hC, hir.trans hC,
    hband hsol.1 hE⟩
  exact (inv_anti₀ hN hNB).trans (inv_le_of_inv_le₀ (him x).1 (him x).2)

/-- The range of the resolvents in the two cases: case (i) by conjugation, case (ii) by the assumed tails. -/
lemma band_of_case {cE : ℝ} (hcE : 0 < cE)
    (hcombes : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      IsRangeOne H → ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ), IsUnit (shiftedArg H S s z g) →
      ∀ a b r : ℝ, 0 ≤ a → 0 < b → ‖H‖ ≤ a → ‖shiftedResolvent H S s z g‖ ≤ b →
      Band (fun p : Λ × Fin M => p.1.1) r (2 * b * Real.exp (-(cE * r) / (1 + 2 * a * b)))
        (shiftedResolvent H S s z g))
    {J N₀ γ : ℝ} {n : ℕ} (hJ : 100 ≤ J) (hn : (1 : ℝ) ≤ n) (hN : 0 ≤ N₀)
    (hlog : Real.log n ≤ J ^ (1 / 2 : ℝ)) (hlogJ : Real.log 2 + 3 * Real.log J + N₀ * J ^ (1 / 2 : ℝ) ≤ cE * J / 3)
    (case : Bool) (S : Matrix Λ Λ ℝ) (s : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : IsRangeOne H) (z : ℂ)
    (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s z g))
    (h1 : case = true → ‖H‖ ≤ J ∧ ‖shiftedResolvent H S s z g‖ ≤ J ^ (3 : ℝ))
    (h2 : case = false → BlockTailsAtMost (J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N₀)) (shiftedResolvent H S s z g)) :
    Band (fun p : Λ × Fin M => p.1.1) (if case then J ^ (5 : ℝ) else J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N₀))
      (shiftedResolvent H S s z g) := by
  have hJ0 : 0 < J := by linarith
  cases case
  swap
  · obtain ⟨hHn, hGn⟩ := h1 rfl
    refine (hcombes Λ M H hH S s z g hu J (J ^ (3 : ℝ)) (J ^ (5 : ℝ)) hJ0.le (Real.rpow_pos_of_pos hJ0 _) hHn hGn).mono
      le_rfl ?_
    exact combes_error hJ hn hcE hN hlog hlogJ
  · exact band_tails fun x => (le_ciSup (Set.finite_range _).bddAbove x).trans (h2 rfl).1

/-- "which fits within the stated radii in both cases". -/
lemma range_le_radius {J γ N₀ c' Cgrid Cside : ℝ} {n m : ℕ} {case : Bool} (hJ : 100 ≤ J) (hγ : 0 < γ) (hN : 0 ≤ N₀)
    (hc : 0 < c') (hn : (1 : ℝ) ≤ n) (hm : (m : ℝ) ≤ N₀ * Real.log n / c' + 2)
    (hlog : Real.log n ≤ J) (hside : case = false → (n : ℝ) ≤ J ^ Cside)
    (hA : 12 * N₀ / c' + 40 + 2 * max Cgrid 0 ≤ J)
    (hrad : 12 * N₀ / c' * max Cside 0 * Real.log J + (38 + 2 * max Cgrid 0) ≤ J ^ (γ / 4)) :
    quantRange (if case then J ^ (5 : ℝ) else J ^ (1 + γ / 4)) (max Cgrid 0 * J) m ≤
      if case then J ^ (8 : ℝ) else J ^ (1 + γ / 2) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set R : ℝ := if case then J ^ (5 : ℝ) else J ^ (1 + γ / 4) with hRd
  have hJR : J ≤ R := by
    rw [hRd]
    split_ifs
    · exact Real.self_le_rpow_of_one_le hJ1 (by norm_num)
    · exact Real.self_le_rpow_of_one_le hJ1 (by linarith)
  have hR1 : 1 ≤ R := hJ1.trans hJR
  set A := 12 * N₀ / c' with hAd
  have hA0 : 0 ≤ A := div_nonneg (by linarith) hc.le
  set A2 := 38 + 2 * max Cgrid 0 with hA2
  have hA20 : 0 ≤ A2 := by
    have := le_max_right Cgrid 0
    linarith
  have hrange : quantRange R (max Cgrid 0 * J) m ≤ R * (A * Real.log n + A2) := by
    have h1 : max Cgrid 0 * J ≤ max Cgrid 0 * R := mul_le_mul_of_nonneg_left hJR (le_max_right _ _)
    have h2 : A * Real.log n = 12 * (N₀ * Real.log n / c') := by rw [hAd]; ring
    have h3 : quantRange R (max Cgrid 0 * J) m ≤ R * (12 * m + 14 + 2 * max Cgrid 0) := by
      unfold quantRange invRange
      have h4 : (2 * (m : ℝ) + 1) * (R + 1) ≤ (2 * (m : ℝ) + 1) * (2 * R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linear_combination 3 * h4 + 2 * h1 + 3 * hR1
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [h2, hA2]
    linarith
  refine hrange.trans ?_
  rw [hRd]
  split_ifs with hcase
  · exact radius_one hJ hA0 hA20 hlog (by linarith)
  · have hlogs : Real.log n ≤ max Cside 0 * Real.log J := by
      have h3 : (n : ℝ) ≤ J ^ max Cside 0 :=
        (hside (by simpa using hcase)).trans (Real.rpow_le_rpow_of_exponent_le hJ1 (le_max_left _ _))
      refine (Real.log_le_log hn0 h3).trans_eq ?_
      rw [Real.log_rpow hJ0]
    have e1 : J ^ (1 + γ / 2) = J ^ (1 + γ / 4) * J ^ (γ / 4) := by
      rw [← Real.rpow_add hJ0]
      ring_nf
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hJ0.le _)
    have h4 := mul_le_mul_of_nonneg_left hlogs hA0
    rw [← mul_assoc] at h4
    linarith

/-- The four quantities of the statement: `T`, `𝒫`, `𝒞` and `α_τ diag(Tᵗ𝟙)`. -/
noncomputable def quantOf (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (κ α vs z₁ z₂ : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f f' : Λ → ℂ) : Fin 4 → Matrix Λ Λ ℂ
  | 0 => Tm 𝒬 κ vs f f'
  | 1 => formP (Tm 𝒬 κ vs f f')
  | 2 => comparisonC (Tm 𝒬 κ vs f f')
      (transfer S (1 - s) (twoRes (shiftedResolvent H S s z₁ f) (shiftedResolvent H S s z₂ f')ᴴ))
  | 3 => α • Matrix.diagonal ((Tm 𝒬 κ vs f f')ᵀ *ᵥ fun _ => 1)

/-- A pair of branches with the bounds of the statement at the input `H`. -/
def Pair (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s N Cfac : ℝ)
    (Ec : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (z₁ z₂ κ₁ vs₁ κ₂ vs₂ κ vs : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : Λ → ℂ) : Prop :=
  SingleB S 𝒬 s N Cfac Ec z₁ κ₁ vs₁ H g₁ ∧ SingleB S 𝒬 s N Cfac Ec z₂ κ₂ vs₂ H g₂ ∧
    TransferFactorBounds S (1 - s) Cfac (Tm 𝒬 κ vs g₁ g₂)
      (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ)

/-- With no orbitals the trace field vanishes, so there is no branch with positive imaginary part. -/
lemma orbitals_pos [Nonempty Λ] {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {s N Cf : ℝ}
    {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop} {z κ vs : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : SingleB S 𝒬 s N Cf E z κ vs H g) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  swap
  · exact hM0
  obtain ⟨x⟩ := (inferInstance : Nonempty Λ)
  have him := (h.2.2.2.1 x).1
  have hsol : g x = siteTrace (shiftedResolvent H S s z g) x := by
    rcases h.1 with ⟨-, h, -⟩ | ⟨hz0, -, h, -⟩
    · exact h.2 x
    · have e' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
      rw [← e'] at h
      exact h.2 x
  have : IsEmpty (Fin M) := by rw [hM0]; infer_instance
  rw [hsol, siteTrace] at him
  simp at him

/-- One step of the path: the four quantities change by little away from the group. -/
lemma one_step (hSt : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) [Nonempty Λ]
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {B δ R e Cf β₀ c' C ε₀ s q : ℝ} {m : ℕ} (hnum : Num Λ M B δ R e Cf β₀ c' C ε₀ m) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hq0 : 0 ≤ q) {𝒬 : Matrix Λ Λ ℂ} (h𝒬 : Band Subtype.val q 0 𝒬) (h𝒬b : Bd 1 𝒬) {z₁ z₂ : ℂ} (hz₁ : 0 ≤ z₁.im)
    (hz₂ : 0 ≤ z₂.im) {N Cfac : ℝ} (hN0 : 0 < N) (hNB : N ≤ B) (hCf : Cfac ≤ Cf)
    {Ec : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hband : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), IsRangeOne H → ∀ (z : ℂ) (g : Λ → ℂ),
      IsUnit (shiftedArg H (walkMatrix c Λ) s z g) → Ec H (shiftedResolvent H (walkMatrix c Λ) s z g) →
      Band (fun p : Λ × Fin M => p.1.1) R e (shiftedResolvent H (walkMatrix c Λ) s z g))
    {κ₁ κ₂ vs₁ vs₂ κ α vs : ℂ} (hκ : ‖κ‖ ≤ B) (hα : ‖α‖ ≤ B) (Q : Finset (Fin 3 → ℤ))
    (v v' : CubeDirection Λ M → ℝ) {h : ℕ} (hh0 : 0 < h) (hδ : δ = 14 * B / h)
    (hnorm : ∀ i ≤ 2 * h, ‖coordMatrix (walkMatrix c Λ) (rotC Q (angle (2 * h) i) v v')‖ ≤ B)
    {k : ℕ} {f₁ f₂ f₁' f₂' : Λ → ℂ}
    (hb : Pair (walkMatrix c Λ) 𝒬 s N Cfac Ec z₁ z₂ κ₁ vs₁ κ₂ vs₂ κ vs
      (coordMatrix (walkMatrix c Λ) (rotC Q (angle (2 * h) k) v v')) f₁ f₂)
    (hb' : Pair (walkMatrix c Λ) 𝒬 s N Cfac Ec z₁ z₂ κ₁ vs₁ κ₂ vs₂ κ vs
      (coordMatrix (walkMatrix c Λ) (rotC Q (angle (2 * h) (k + 1)) v v')) f₁' f₂') (j : Fin 4) :
    Near Subtype.val Q (quantRange R q m) (B ^ 42 * (e + δ ^ 2))
      (quantOf (walkMatrix c Λ) 𝒬 s κ α vs z₁ z₂
          (coordMatrix (walkMatrix c Λ) (rotC Q (angle (2 * h) (k + 1)) v v')) f₁' f₂' j -
        quantOf (walkMatrix c Λ) 𝒬 s κ α vs z₁ z₂
          (coordMatrix (walkMatrix c Λ) (rotC Q (angle (2 * h) k) v v')) f₁ f₂ j) := by
  set S := walkMatrix c Λ with hSd
  set H : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => coordMatrix S (rotC Q (angle (2 * h) i) v v') with hHd
  have hS : IsWalk S := isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  have hM0 : 0 < M := orbitals_pos hb.1
  have hB0 : 0 ≤ B := (hN0.trans_le hNB).le
  have hCfB : Cf ≤ B := hnum.cfB
  have hgood : ∀ (i : ℕ) (z κ' vs' : ℂ) (f : Λ → ℂ),
      SingleB S 𝒬 s N Cfac Ec z κ' vs' (H i) f → Good S s B Cf R e (H i) z f := by
    intro i z κ' vs' f hf
    exact good_of_singleB (QD.Lib.CoordHerm.coordMatrix_herm _ _) hN0 hNB hCf hCfB hf (hband _ (coordMatrix_rangeOne _ _) z f)
  have huniq : ∀ (i : ℕ) (z : ℂ), 0 ≤ z.im → Uniq S s (H i) z := fun i z hz0 =>
    uniq_of_stability hSt hc0 hc1 hbox hc hdeg hM0 (QD.Lib.CoordHerm.coordMatrix_herm _ _) hs0 hs1 hz0 hS
  have hstepn : ‖H (k + 1) - H k‖ ≤ δ := by
    have h0 := hnorm 0 (Nat.zero_le _)
    have h1 := hnorm h (by omega)
    have h2 := hnorm (2 * h) le_rfl
    rw [angle_zero] at h0
    rw [angle_middle hh0] at h1
    rw [angle_last (by omega)] at h2
    refine (rot_lipschitz S Q v v' h0 h1 h2 _ _).trans ?_
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh0
    have e2 : angle (2 * h) (k + 1) - angle (2 * h) k = Real.pi / (4 * h) := by
      unfold angle
      push_cast
      ring
    rw [e2, abs_of_nonneg (by positivity), hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hh']
    have := mul_le_mul_of_nonneg_left Real.pi_le_four (show 0 ≤ 14 * B * h by positivity)
    linarith
  have hEn : Near (fun p : Λ × Fin M => p.1.1) Q 1 0 (H (k + 1) - H k) := rot_near S Q _ _ v v'
  have hm₁ := moved hS hnum (by linarith) (by linarith) (hgood k _ _ _ _ hb.1) (hgood (k + 1) _ _ _ _ hb'.1)
    hstepn hEn (huniq _ _ hz₁)
  have hm₂ := moved hS hnum (by linarith) (by linarith) (hgood k _ _ _ _ hb.2.1) (hgood (k + 1) _ _ _ _ hb'.2.1)
    hstepn hEn (huniq _ _ hz₂)
  have hdata : QData Λ M B δ R e Cf β₀ c' C ε₀ s q m S 𝒬 κ α :=
    ⟨hnum, hS, by linarith, by linarith, h𝒬, h𝒬b, hq0, hκ, hα⟩
  have weaken : ∀ {T X : Matrix Λ Λ ℂ}, TransferFactorBounds S (1 - s) Cfac T X →
      TransferFactorBounds S (1 - s) Cf T X := fun h =>
    ⟨h.1.trans hCf, h.2.1.trans hCf, h.2.2.1, h.2.2.2.trans hCf⟩
  have hF := weaken hb.2.2
  have hF' := weaken hb'.2.2
  obtain ⟨n0, n1, n3⟩ := near_simple (vs := vs) hdata hm₁ hm₂ hF.1 hF'.1
  have n2 := near_C (vs := vs) hdata (hgood k _ _ _ _ hb.1) (hgood k _ _ _ _ hb.2.1)
    (hgood (k + 1) _ _ _ _ hb'.1) (hgood (k + 1) _ _ _ _ hb'.2.1) hm₁ hm₂ hF hF'
  match j with
  | 0 => exact n0
  | 1 => exact n1
  | 2 => exact n2
  | 3 => exact n3

end QD.M9Locality
