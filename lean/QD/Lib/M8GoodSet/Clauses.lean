module

public import QD.Lib.OrbSiteFacts
public import QD.Lib.M8GoodSet.Set
public import QD.Lib.M8GoodSet.Cap
public import QD.Lib.SiteFacts
public import QD.Lib.MomentKernel

/-!
# `QD.Lib.M8GoodSet`: the clauses of the stop put the state in the good set

§13.2 (clauses (i), (ii) of the stop) and Definition 13.1. At a time-side where
the clauses of the stop hold for the input `A` and the initial input `A₀` satisfies the initial estimate, the upper solution `g`
of `A` at `z_j = E' + iη` has the bounds of the evolution (`liveAt_of_clauses`):
* `‖G_{xy}‖ ≤ ‖(G₀)_{xy}‖ + ℓ_in^{-0.01} ≤ R_in + ℓ_in^{-0.01} ≤ R²` (clause (i) and Definition 13.1 (i), the profile is `≤ 1`);
* `Im gₓ ≥ Im g₀ₓ - ‖(G - G₀)_{xx}‖ ≥ R_in⁻¹ - ℓ_in^{-0.01} ≥ R⁻²` and `Im gₓ ≤ ‖G_{xx}‖ ≤ R²`;
* `‖X⁺ - K⁺‖ ≤ μh²` (the second term of `distFromWalk`, `(τ + η)‖X⁺ - K⁺‖ < μ`), `‖X⁺⁺ - K⁺⁺‖ ≤ μh²` (`distSame`), and
  `‖X⁺‖ ≤ ‖K⁺‖ + μh² ≤ 4h²` (`‖K⁺‖ ≤ h²`, `QD.Lib.Moment.walkKernel_norm_le`).
Clause (ii) gives `momentQ` before a time `u_*` up to which `h̃ ≤ 2h` (`momentQ_of_clauses`). Hence the state is in the good set
(`mem_goodSet_of_clauses`), in the form of the hypothesis `hF` of `le_stop_of_reached` (`hF_goodSet`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.M8GoodSet

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma block_sub' (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (G - G₀) x y = block G x y - block G₀ x y := rfl

lemma profile_le_one {Cpr q J : ℝ} (h : 0 ≤ Cpr * q * J) (hq : 0 ≤ q) (x y : Fin 3 → ℤ) : profile Cpr q J x y ≤ 1 := by
  unfold profile
  have hd : (0 : ℝ) ≤ (supDist x y : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (supDist x y : ℝ) / (Cpr * q * J) := div_nonneg hd h
  refine (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) (Real.rpow_nonneg (by linarith) _)
    zero_le_one).trans_eq (one_mul 1)

lemma startTime_mem {ℓin : ℝ} (hL : 1 ≤ ℓin) : 0 ≤ M8.startTime ℓin ∧ M8.startTime ℓin ≤ 1 := by
  unfold M8.startTime
  rw [rpow_neg_two (by linarith)]
  have h1 : (ℓin ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h0 : 0 < (ℓin ^ 2)⁻¹ := by positivity
  constructor <;> linarith

variable {cstar : ℝ} {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}

/-- The bounds of Definition 13.1 (i) at the upper solution of the initial input. -/
lemma initial_bounds (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA₀ : A₀.IsHermitian)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    {g₀ : Λ → ℂ} (hg₀ : IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀) :
    (∀ x y, ‖block (shiftedResolvent A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀) x y‖ ≤
      M8.radius ℓin) ∧ ∀ x, (M8.radius ℓin)⁻¹ ≤ (g₀ x).im := by
  obtain ⟨-, hj'⟩ := hinit
  obtain ⟨g', hg', hcl⟩ := hj' j hj
  have hs0 := startTime_mem hL
  have e : g' = g₀ := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA₀ hs0.1 hs0.2 (Or.inl hg') (Or.inl hg₀)
  subst e
  obtain ⟨⟨-, him, hblk⟩, -⟩ := hcl
  have hR0 : 0 ≤ M8.radius ℓin := Real.rpow_nonneg (by linarith) _
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [← matOpNorm_eq_norm]
    exact (hblk x y).trans (mul_le_of_le_one_right hR0 (profile_le_one hCq hq _ _))
  · rw [hg'.2.1.2 x]
    exact (QD.Lib.SiteFacts.im_siteTrace_bounds hM (block _ x x) (him x).1 (him x).2).1

/-- From `(τ + η) N < μ` to `N ≤ μ h²`. -/
lemma le_mul_heightLength_sq {u η N : ℝ} (hpos : 0 < 1 - u + η) (h : (1 - u + η) * N < μ) :
    N ≤ μ * heightLength (1 - u) η ^ 2 := by
  rw [QD.Lib.PersistShared.heightLength_sq hpos, le_mul_inv_iff₀ hpos]
  linarith

variable {qpol qstar qmax : ℕ}

/-- **The clauses of the stop give the upper solution with the bounds of the evolution.** -/
theorem liveAt_of_clauses (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {E' η A' : ℝ}
    (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 < η) (hη1 : η ≤ 1) (hEA : |E'| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3)
    {n : ℕ} {R : ℝ} (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hun : heightLength (1 - u) η ≤ n) {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA₀ : A₀.IsHermitian)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀) {g₀ : ℕ → Λ → ℂ}
    (hg₀ : ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    (hcl : M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax) :
    ∃ g, IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g ∧
      M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n R μ
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) g := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨hblk0, him0⟩ := initial_bounds hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hA₀ hinit hj (hg₀ j hj)
  have hg0 := hg₀ j hj
  obtain ⟨g, hg, hd, hs, hb, -⟩ := hcl j hj
  rw [hz] at hblk0 hg0 hg hd hs hb
  set S := walkMatrix c Λ with hS
  set m := scStieltjes ⟨E', η⟩ with hm
  set G := shiftedResolvent A S u ⟨E', η⟩ g with hG
  set G₀ := shiftedResolvent A₀ S (M8.startTime ℓin) ⟨E', η⟩ (g₀ j) with hG₀
  have hpos : 0 < 1 - u + η := by linarith
  have hh0 : 0 ≤ heightLength (1 - u) η ^ 2 := sq_nonneg _
  -- clause (i): the distances
  have hX1 : matOpNorm (twoRes G Gᴴ - walkKernel S u m (conj m)) ≤ μ * heightLength (1 - u) η ^ 2 := by
    unfold distFromWalk distOpp at hd
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, QD.Lib.Semicircle.scStieltjes_conj] at hd
    have h2 := lt_of_le_of_lt (le_self_add.trans' le_add_self) hd
    rw [ENNReal.ofReal_lt_ofReal_iff'] at h2
    refine le_mul_heightLength_sq hpos ?_
    have hn : ‖(((⟨E', η⟩ : ℂ).im : ℝ) : ℂ)‖ = η := by
      rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
    rw [hn] at h2
    exact h2.1
  have hX2 : matOpNorm (twoRes G G - walkKernel S u m m) ≤ μ * heightLength (1 - u) η ^ 2 :=
    le_mul_heightLength_sq hpos hs
  have hmv : QD.Lib.Moment.mval E' η = m := by simp only [QD.Lib.Moment.mval_eq, hη, ↓reduceIte, hm]
  have hK := (QD.Lib.Moment.walkKernel_norm_le (Λ := Λ) hEA hA2 hη.le hη1 hc' hdeg hu0 hpos).2
  rw [hmv] at hK
  have hX4 : matOpNorm (twoRes G Gᴴ) ≤ 4 * heightLength (1 - u) η ^ 2 := by
    rw [matOpNorm_eq_norm] at hX1 ⊢
    have := norm_le_norm_add_norm_sub' (twoRes G Gᴴ) (walkKernel S u m (conj m))
    nlinarith
  -- the blocks and the trace field
  have hdg : ∀ x, ‖g x - g₀ j x‖ < ℓin ^ (-0.01 : ℝ) := fun x => by
    rw [hg.2.1.2 x, hg0.2.1.2 x, ← QD.Lib.OrbSiteFacts.siteTrace_sub]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans_lt (hb x x)
  refine ⟨g, hg, fun x y => ?_, fun x => ⟨?_, ?_⟩, hX4, hX2, hun, hX1⟩
  · have h1 := norm_le_norm_add_norm_sub' (block G x y) (block G₀ x y)
    have h2 := hb x y
    rw [block_sub', matOpNorm_eq_norm] at h2
    rw [matOpNorm_eq_norm]
    linarith [hblk0 x y]
  · have h1 := Complex.abs_im_le_norm (g x - g₀ j x)
    rw [Complex.sub_im] at h1
    have h2 := him0 x
    have h3 := hdg x
    have h4 := (abs_le.1 h1).1
    linarith
  · have h2 := hb x x
    rw [block_sub', matOpNorm_eq_norm] at h2
    have h1 := norm_le_norm_add_norm_sub' (block G x x) (block G₀ x x)
    have h3 : (g x).im ≤ ‖block G x x‖ := by
      rw [← matOpNorm_eq_norm, hg.2.1.2 x]
      exact (Complex.im_le_norm _).trans (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x)
    linarith [hblk0 x x]

/-- **The good set contains the states at which the clauses of the stop hold** (the hypothesis `hF` of `le_stop_of_reached`),
for a condition `Q` implied by the clauses. -/
theorem hF_goodSet (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {E' η A' : ℝ}
    (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 < η) (hη1 : η ≤ 1) (hEA : |E'| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3)
    {n : ℕ} {R : ℝ} (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ)) {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ n)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (hQ : ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), 0 ≤ u → u ≤ 1 → A.IsHermitian →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ∀ g, IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g → Q u A A₀ g) :
    ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        goodSet c sa sb E' η n R μ Q := by
  intro u A A₀ g₀ hsu hub hA hA₀ hinit hg₀ hcl
  have hu0 : (0 : ℝ) ≤ u := u.2
  have hu1 : (u : ℝ) ≤ 1 := hub.le.trans hb1
  obtain ⟨g, hg, hev⟩ := liveAt_of_clauses hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz hη hη1 hEA hA2 hμ hRb hRi
    hu0 hu1 (hhn u (NNReal.coe_le_coe.2 hsu) hub.le) hA₀ hinit hg₀ hcl
  exact ⟨⟨NNReal.coe_le_coe.2 hsu, hub.le⟩, hA, g, hg, hev, hQ u A A₀ g₀ hu0 hu1 hA hcl g hg⟩

end QD.Lib.M8GoodSet
