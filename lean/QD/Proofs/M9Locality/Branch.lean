module

public import QD.Proofs.M9Locality.Matrices
public import QD.Statements.M1.Stability
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lemma 14.10: continuation of a branch to a nearby input

"Positivity and the repeated inverse bound continue the real branch by the implicit function theorem and Proposition 5.1"
(proof of Lemma 14.10): a contraction produces a solution of the shifted equation near a given one, and the uniqueness
clauses of Proposition 5.1 identify it with any branch at the new input.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate NNReal

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {s B δ : ℝ} {z : ℂ}
  {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ}

/-- A branch of the shifted equation with the bounds of §14.7 used at one input. -/
structure Core (S : Matrix Λ Λ ℝ) (s B : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Prop where
  herm : H.IsHermitian
  unit : IsUnit (shiftedArg H S s z g)
  trace : ∀ x, g x = siteTrace (shiftedResolvent H S s z g) x
  res : ‖shiftedResolvent H S s z g‖ ≤ B
  im : ∀ x, B⁻¹ ≤ (g x).im
  runit : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))
  rinv : ‖(1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))⁻¹‖ ≤ B

/-- The solutions among which Proposition 5.1 gives uniqueness. -/
def IsCand (S : Matrix Λ Λ ℝ) (s : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Prop :=
  SolvesShifted H S s z g ∧ (∀ x, 0 < (g x).im) ∧
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))

/-- Uniqueness of the branch at the input `H` and the parameter `z`. -/
def Uniq (S : Matrix Λ Λ ℝ) (s : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) : Prop :=
  ∀ g h : Λ → ℂ, IsCand S s H z g → IsCand S s H z h → g = h

lemma uniq_of_stability (hSt : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hs0 : 0 ≤ s) (hs1 : s < 1) (hz : 0 ≤ z.im)
    (hS : IsWalk (walkMatrix c Λ)) : Uniq (walkMatrix c Λ) s H z := by
  intro g h hg hh
  obtain ⟨h1, -, h3⟩ := hSt cstar hc0 hc1 Λ hΛ c hc hdeg M hM H hH s hs0 hs1.le
  rcases hz.lt_or_eq with hz | hz
  · exact (h1 z hz).unique ⟨hz, hg.1, fun x => (hg.2.1 x).le⟩ ⟨hz, hh.1, fun x => (hh.2.1 x).le⟩
  have hzE : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
  have pos : ∀ f : Λ → ℂ, IsCand (walkMatrix c Λ) s H z f → IsPositiveBranch H (walkMatrix c Λ) s z.re f := by
    intro f hf
    unfold IsPositiveBranch
    rw [← hzE]
    refine ⟨hs1, hf.1, fun x => ?_, hf.2.2⟩
    have hex : ∃ y, 0 < walkMatrix c Λ x y := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => hcon y
      rw [hS.row x] at this
      norm_num at this
    obtain ⟨y, hy⟩ := hex
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hS.nonneg x w) (hf.2.1 w).le)
      ⟨y, Finset.mem_univ _, mul_pos hy (hf.2.1 y)⟩
  exact ((h3 (by linarith) z.re h (pos h hh)).1 g (pos g hg))

/-- Perturbation of an inverse. -/
lemma perturb_inv {n : Type*} [Fintype n] [DecidableEq n] {A A' : Matrix n n ℂ} {b η : ℝ} (hu : IsUnit A)
    (hA : ‖A⁻¹‖ ≤ b) (hE : ‖A' - A‖ ≤ η) (hb : 0 ≤ b) (hsmall : b * η ≤ 1 / 2) :
    IsUnit A' ∧ ‖A'⁻¹‖ ≤ 2 * b ∧ ‖A'⁻¹ - A⁻¹‖ ≤ 2 * b ^ 2 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hE
  have h1 : ‖A⁻¹ * (A' - A)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hA hE (norm_nonneg _) hb).trans hsmall)
  have hu' : IsUnit A' := by
    have h2 := isUnit_one_sub_of_norm_lt_one (x := -(A⁻¹ * (A' - A))) (by rw [norm_neg]; linarith)
    have h3 : A' = A * (1 - -(A⁻¹ * (A' - A))) := by
      rw [sub_neg_eq_add, mul_add, mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mul, add_sub_cancel]
    rw [h3]
    exact hu.mul h2
  have e := inv_sub_inv_eq hu hu'
  have h4 : ‖A'⁻¹ - A⁻¹‖ ≤ b * η * ‖A'⁻¹‖ := by
    rw [e, norm_neg]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul hA hE (norm_nonneg _) hb)
  have h5 : ‖A'⁻¹‖ ≤ 2 * b := by
    have h6 : ‖A'⁻¹‖ ≤ ‖A⁻¹‖ + ‖A'⁻¹ - A⁻¹‖ := by
      have := norm_add_le A⁻¹ (A'⁻¹ - A⁻¹)
      rwa [add_sub_cancel] at this
    have h7 := mul_le_mul_of_nonneg_right hsmall (norm_nonneg A'⁻¹)
    linarith
  refine ⟨hu', h5, h4.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg hb hη)).trans_eq ?_
  ring

lemma twoRes_sub_sub {σ : Type*} (A A' C C' : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes A' C' - twoRes A C = twoRes (A' - A) C' + twoRes A (C' - C) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, twoRes, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  ring

/-- The difference of two `𝒳` with entries bounded through the operator norms. -/
lemma bd_twoRes_sub {σ : Type*} [Fintype σ] [DecidableEq σ] {A A' C C' : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    {a c a' c' : ℝ} (hA : ‖A‖ ≤ a) (hC' : ‖C'‖ ≤ c') (hA' : ‖A' - A‖ ≤ a') (hC : ‖C' - C‖ ≤ c) (hM : (M : ℝ) ≤ B) :
    Bd (B * (a' * c' + a * c)) (twoRes A' C' - twoRes A C) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hc : 0 ≤ c := (norm_nonneg _).trans hC
  have ha' : 0 ≤ a' := (norm_nonneg _).trans hA'
  have hc' : 0 ≤ c' := (norm_nonneg _).trans hC'
  intro x y
  rw [twoRes_sub_sub, Matrix.add_apply, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_twoRes_apply_le ha' hc' (fun i j => Bd.of_norm hA' _ _) (fun i j => Bd.of_norm hC' _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right hM (mul_nonneg ha' hc')
  · refine (norm_twoRes_apply_le ha hc (fun i j => Bd.of_norm hA _ _) (fun i j => Bd.of_norm hC _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right hM (mul_nonneg ha hc)

lemma norm_mulVec_le_card {Y : Matrix Λ Λ ℂ} {v : Λ → ℂ} {b F : ℝ} (h : Bd b Y) (hv : ∀ y, ‖v y‖ ≤ F) (hb : 0 ≤ b)
    (hF : 0 ≤ F) (hc : (Fintype.card Λ : ℝ) ≤ B) (x : Λ) : ‖(Y *ᵥ v) x‖ ≤ B * (b * F) := by
  refine norm_sum_le_card (fun y => ?_) (mul_nonneg hb hF) hc
  rw [norm_mul]
  exact mul_le_mul (h x y) (hv y) (norm_nonneg _) hb

/-- The sizes of the cube and the orbital space, and the smallness of the change of the input. -/
structure Sizes (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (B δ : ℝ) : Prop where
  big : 100 ≤ B
  orb : (Fintype.card (Λ × Fin M) : ℝ) ≤ B
  site : (Fintype.card Λ : ℝ) ≤ B
  orbitals : (M : ℝ) ≤ B
  pos : 0 ≤ δ
  small : δ ≤ (B ^ 20)⁻¹

lemma Sizes.pow_mul (h : Sizes Λ M B δ) {k : ℕ} (hk : k < 20) : B ^ k * δ ≤ B⁻¹ := by
  have hB : (0 : ℝ) < B := by linarith [h.big]
  have h1 : B ^ (k + 1) ≤ B ^ 20 := pow_le_pow_right₀ (by linarith [h.big]) hk
  have h2 : B ^ (k + 1) * δ ≤ 1 := by
    refine (mul_le_mul h1 h.small h.pos (pow_nonneg hB.le _)).trans_eq ?_
    exact mul_inv_cancel₀ (pow_ne_zero _ hB.ne')
  rw [inv_eq_one_div, le_div_iff₀ hB]
  calc B ^ k * δ * B = B ^ (k + 1) * δ := by ring
    _ ≤ 1 := h2

lemma Sizes.inv_le (h : Sizes Λ M B δ) : B⁻¹ ≤ 1 / 100 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) h.big

/-- A solution of the shifted equation at the nearby input `H'`, close to the branch at `H`. -/
lemma exists_near (hS : IsWalk S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hz : Sizes Λ M B δ) (hc : Core S s B H z g)
    (hE : ‖H' - H‖ ≤ δ) :
    ∃ h : Λ → ℂ, IsCand S s H' z h ∧ ∀ x, ‖h x - g x‖ ≤ 4 * B ^ 4 * δ := by
  have hB100 := hz.big
  have hB : (0 : ℝ) < B := by linarith
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hδ := hz.pos
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1
  set G := shiftedResolvent H S s z g with hG
  set X0 := twoRes G G with hX0
  set Y := 1 - τ • (X0 * cplx S) with hY
  set R := Y⁻¹ with hR
  have hYu : IsUnit Y := hc.runit
  have hRn : ‖R‖ ≤ B := hc.rinv
  have hRY : R * Y = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hYu)
  have hYR : Y * R = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hYu)
  set ρ : ℝ := 4 * B ^ 4 * δ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set η : ℝ := 5 * B ^ 4 * δ with hη
  have hδη : δ + ρ ≤ η := by
    have : δ ≤ B ^ 4 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hB1)
    rw [hρ, hη]; linarith
  have hη0 : 0 ≤ η := by positivity
  have hBη : B * η ≤ 1 / 2 := by
    have h5 := hz.pow_mul (k := 5) (by norm_num)
    have := hz.inv_le
    have e : B * η = 5 * (B ^ 5 * δ) := by rw [hη]; ring
    rw [e]; linarith
  set Φ : (Λ → ℂ) → Λ → ℂ := fun h x => siteTrace (shiftedResolvent H' S s z h) x with hΦ
  set F : (Λ → ℂ) → Λ → ℂ := fun h => h - R *ᵥ (h - Φ h) with hF
  have near : ∀ h : Λ → ℂ, (∀ x, ‖h x - g x‖ ≤ ρ) → ∀ η' : ℝ, δ + ρ ≤ η' → B * η' ≤ 1 / 2 →
      IsUnit (shiftedArg H' S s z h) ∧ ‖shiftedResolvent H' S s z h‖ ≤ 2 * B ∧
        ‖shiftedResolvent H' S s z h - G‖ ≤ 2 * B ^ 2 * η' := by
    intro h hh η' h1 h2
    refine perturb_inv hc.unit hc.res ?_ hB.le h2
    rw [shiftedArg_sub]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add hE ?_) h1)
    rw [← hτ, norm_smul]
    refine (mul_le_mul hτn (norm_orbDiag_le (F := ρ) (fun y => hS.norm_mulVec (fun w => ?_) y) hρ0)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact hh w
  have hgg : ‖shiftedResolvent H' S s z g - G‖ ≤ 2 * B ^ 2 * δ := by
    have hBδ : B * δ ≤ 1 / 2 := by
      have h1 := hz.pow_mul (k := 1) (by norm_num)
      rw [pow_one] at h1
      linarith [hz.inv_le]
    refine (perturb_inv hc.unit hc.res ?_ hB.le hBδ).2.2
    rw [shiftedArg_sub, sub_self, Matrix.mulVec_zero]
    have : (orbDiag (0 : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
      ext p q; simp [orbDiag, Matrix.diagonal_apply]
    rwa [this, smul_zero, sub_zero]
  have hRbd : Bd B R := Bd.of_norm hRn
  have hFg : dist (F g) g ≤ ρ / 2 := by
    rw [dist_eq_norm, hF]
    change ‖g - R *ᵥ (g - Φ g) - g‖ ≤ ρ / 2
    rw [sub_sub_cancel_left, norm_neg]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    refine (norm_mulVec_le_card (F := 2 * B ^ 2 * δ) hRbd (fun y => ?_) hB.le (by positivity) hz.site x).trans_eq
      (by rw [hρ]; ring)
    rw [Pi.sub_apply, hc.trace y, norm_sub_rev, ← hG]
    change ‖siteTrace (shiftedResolvent H' S s z g) y - siteTrace G y‖ ≤ _
    rw [← QD.Lib.OrbSiteFacts.siteTrace_sub]
    exact norm_siteTrace_le (by positivity) fun a => Bd.of_norm hgg _ _
  have hlip : ∀ h₁ h₂ : Λ → ℂ, (∀ x, ‖h₁ x - g x‖ ≤ ρ) → (∀ x, ‖h₂ x - g x‖ ≤ ρ) →
      dist (F h₁) (F h₂) ≤ (1 / 2 : ℝ) * dist h₁ h₂ := by
    intro h₁ h₂ b₁ b₂
    obtain ⟨u1, n1, d1⟩ := near h₁ b₁ η hδη hBη
    obtain ⟨u2, n2, d2⟩ := near h₂ b₂ η hδη hBη
    set G₁ := shiftedResolvent H' S s z h₁ with hG₁
    set G₂ := shiftedResolvent H' S s z h₂ with hG₂
    have hdiff : Φ h₁ - Φ h₂ = τ • (twoRes G₂ G₁ *ᵥ (cplx S *ᵥ (h₁ - h₂))) := by
      have e := siteTrace_resolvent_sub (s := s) u2 u1
      rw [← hτ, ← hG₁, ← hG₂, sub_self] at e
      refine e.trans (sub_eq_self.2 (funext fun x => ?_))
      simp [siteTrace]
    have hdec : F h₁ - F h₂ = R *ᵥ (τ • ((twoRes G₂ G₁ - X0) *ᵥ (cplx S *ᵥ (h₁ - h₂)))) := by
      have hid : h₁ - h₂ = R *ᵥ (Y *ᵥ (h₁ - h₂)) := by rw [Matrix.mulVec_mulVec, hRY, Matrix.one_mulVec]
      have hYv : Y *ᵥ (h₁ - h₂) = (h₁ - h₂) - τ • (X0 *ᵥ (cplx S *ᵥ (h₁ - h₂))) := by
        rw [hY, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      have e1 : F h₁ - F h₂ = (h₁ - h₂) - R *ᵥ ((h₁ - h₂) - (Φ h₁ - Φ h₂)) := by
        simp only [hF, Matrix.mulVec_sub]
        abel
      rw [e1]
      nth_rewrite 1 [hid]
      rw [← Matrix.mulVec_sub, hYv, hdiff, Matrix.sub_mulVec, smul_sub]
      congr 1
      abel
    rw [dist_eq_norm, dist_eq_norm, hdec]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    have hXb : Bd (B * (6 * B ^ 3 * η)) (twoRes G₂ G₁ - X0) := by
      refine (bd_twoRes_sub (a := B) (a' := 2 * B ^ 2 * η) (c := 2 * B ^ 2 * η) (c' := 2 * B)
        hc.res n1 d2 d1 hz.orbitals).mono (le_of_eq (by ring))
    have hin : ∀ y, ‖(τ • ((twoRes G₂ G₁ - X0) *ᵥ (cplx S *ᵥ (h₁ - h₂)))) y‖ ≤
        B * (B * (6 * B ^ 3 * η) * ‖h₁ - h₂‖) := by
      intro y
      rw [Pi.smul_apply, norm_smul]
      refine (mul_le_mul hτn (norm_mulVec_le_card (F := ‖h₁ - h₂‖) hXb (fun w => hS.norm_mulVec
        (fun v => norm_le_pi_norm (h₁ - h₂) v) w) (by positivity) (norm_nonneg _) hz.site y)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (norm_mulVec_le_card hRbd hin hB.le (by positivity) hz.site x).trans ?_
    have e : B * (B * (B * (B * (6 * B ^ 3 * η) * ‖h₁ - h₂‖))) = (30 * (B ^ 11 * δ)) * ‖h₁ - h₂‖ := by
      rw [hη]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h11 := hz.pow_mul (k := 11) (by norm_num)
    linarith [hz.inv_le]
  have mem : ∀ h : Λ → ℂ, h ∈ Metric.closedBall g ρ ↔ dist h g ≤ ρ := fun h => Metric.mem_closedBall
  have coord : ∀ h : Λ → ℂ, h ∈ Metric.closedBall g ρ → ∀ x, ‖h x - g x‖ ≤ ρ := by
    intro h hh x
    rw [mem, dist_eq_norm] at hh
    exact (norm_le_pi_norm (h - g) x).trans hh
  have gmem : g ∈ Metric.closedBall g ρ := Metric.mem_closedBall_self hρ0
  have maps : Set.MapsTo F (Metric.closedBall g ρ) (Metric.closedBall g ρ) := by
    intro h hh
    rw [mem]
    have h1 := hlip h g (coord h hh) (coord g gmem)
    have h2 := (mem h).1 hh
    linarith [dist_triangle (F h) (F g) g]
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (maps.restrict F _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact hlip a.1 b.1 (coord _ a.2) (coord _ b.2)
  obtain ⟨h, hmem, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps gmem (edist_ne_top _ _)
  have hb := coord h hmem
  obtain ⟨u1, n1, d1⟩ := near h hb η hδη hBη
  have hsol : h = Φ h := by
    have h1 : R *ᵥ (h - Φ h) = 0 := sub_eq_self.1 hfix
    have h2 := congrArg (fun v => Y *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, hYR, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact sub_eq_zero.1 h2
  refine ⟨h, ⟨⟨u1, fun x => congrFun hsol x⟩, fun x => ?_, ?_⟩, hb⟩
  · have h1 : (g x).im - (h x).im ≤ ρ := by
      refine le_trans ?_ (hb x)
      rw [norm_sub_rev, ← Complex.sub_im]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h2 : ρ < B⁻¹ := by
      have h6 := hz.pow_mul (k := 6) (by norm_num)
      have h4 : 0 ≤ B ^ 4 * δ := by positivity
      have h7 : 100 * (B ^ 4 * δ) ≤ B ^ 6 * δ := by
        have : (100 : ℝ) ≤ B ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right this h4
        calc 100 * (B ^ 4 * δ) ≤ B ^ 2 * (B ^ 4 * δ) := this
          _ = B ^ 6 * δ := by ring
      have h8 : 0 < B⁻¹ := inv_pos.2 hB
      rw [hρ]; linarith
    linarith [hc.im x]
  · set Gh := shiftedResolvent H' S s z h with hGh
    set E := τ • ((twoRes Gh Gh - X0) * cplx S) with hEd
    have hfac : 1 - τ • (twoRes Gh Gh * cplx S) = Y * (1 - R * E) := by
      rw [mul_sub, mul_one, ← Matrix.mul_assoc, hYR, Matrix.one_mul, hY, hEd, Matrix.sub_mul, smul_sub]
      abel
    have hXn : ‖twoRes Gh Gh - X0‖ ≤ B * (B * (6 * B ^ 3 * η)) := by
      refine norm_le_of_bd ?_ (by positivity) hz.site
      exact (bd_twoRes_sub (a := B) (a' := 2 * B ^ 2 * η) (c := 2 * B ^ 2 * η) (c' := 2 * B)
        hc.res n1 d1 d1 hz.orbitals).mono (le_of_eq (by ring))
    have hEn : ‖E‖ ≤ B * (B * (6 * B ^ 3 * η)) := by
      rw [hEd, norm_smul]
      refine (mul_le_mul hτn (norm_mul_le _ _) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact (mul_le_mul hXn hS.norm_le_one (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hsmall : ‖R * E‖ < 1 := by
      refine (norm_mul_le _ _).trans_lt ((mul_le_mul hRn hEn (norm_nonneg _) hB.le).trans_lt ?_)
      have e : B * (B * (B * (6 * B ^ 3 * η))) = 30 * (B ^ 10 * δ) := by rw [hη]; ring
      rw [e]
      have h10 := hz.pow_mul (k := 10) (by norm_num)
      linarith [hz.inv_le]
    change IsUnit (1 - τ • (twoRes Gh Gh * cplx S))
    rw [hfac]
    exact hYu.mul (isUnit_one_sub_of_norm_lt_one hsmall)

/-- Two branches at nearby inputs are close. -/
lemma branch_close (hS : IsWalk S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hz : Sizes Λ M B δ) (hc : Core S s B H z g)
    (hc' : Core S s B H' z g') (hE : ‖H' - H‖ ≤ δ) (hu : Uniq S s H' z) :
    ∀ x, ‖g' x - g x‖ ≤ 4 * B ^ 4 * δ := by
  obtain ⟨h, hcand, hb⟩ := exists_near hS hs0 hs1 hz hc hE
  have hg' : IsCand S s H' z g' :=
    ⟨⟨hc'.unit, hc'.trace⟩, fun x => (inv_pos.2 (show (0 : ℝ) < B by linarith [hz.big])).trans_le (hc'.im x), hc'.runit⟩
  rw [hu g' h hg' hcand]
  exact hb

end QD.M9Locality
