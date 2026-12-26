module

public import QD.Defs.M4.Setting
public import QD.Proofs.M9Change.Change
public import QD.Proofs.M9Change.Old
public import QD.Proofs.M9Change.Step
public import QD.Proofs.M9Change.Tails
public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.Stability
public import QD.Statements.M7.Paramchange
public import QD.Statements.M9.M9Change
public import QD.Statements.M9.M9ProfileproductClaim
public import QD.Statements.M9.M9WalkClaim
public import QD.Lib.BulkInterval
public import QD.Lib.SiteFacts

/-!
# Lemma 14.19 (changes of spectral parameter) 

Lemma 14.2 at the old parameter gives the hypotheses of Proposition 12.1 (`Old.lean`), which gives the new solutions on the
branch and the changes of the traces, blocks and two-resolvent matrices; the identity `G = G₀ + GΥG₀` carries the middle
profile and the tails over (`Sums.lean`, `Tails.lean`); the displacement errors change by the multiplier estimate on the cutoff
and the tails and (14.32) beyond it (`Displacement.lean`). All conditions "`J` large" are in `Large.lean`.

The identification of the branch with its limit from positive height is part of Proposition 12.1 (it takes a real old
parameter), and Lemma 5.5 enters only through `M9WalkClaim`: these two inputs are not read.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

open Filter Topology QD.Lib.BulkInterval

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The energies of the parameters near `E ∈ I_j` stay in the bulk. -/
lemma abs_re_le_of_near {a b A E Cbulk B J ρ : ℝ} {j : ℕ} (hab : a ≤ b) (hA : ∀ x ∈ Set.Icc a b, |x| ≤ A)
    (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk j) (hbulk : bulkEnlargement M B Cbulk j ≤ (2 - A) / 8)
    (hnear : ρ * J ^ (-10 : ℝ) ≤ (2 - A) / 8) (hA2 : A < 2) {z : ℂ} (hz : ‖z - E‖ ≤ ρ * J ^ (-10 : ℝ)) :
    |E| ≤ (14 + A) / 8 ∧ |z.re| ≤ (14 + A) / 8 := by
  have h1 := abs_le_of_mem_intervalJ hab hA hE
  have h2 : |z.re - E| ≤ (2 - A) / 8 := by
    refine le_trans ?_ (hz.trans hnear)
    have := Complex.abs_re_le_norm (z - E)
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have h3 := abs_sub_abs_le_abs_sub z.re E
  constructor <;> linarith

/-- The entries of `K_s(z, z̄)` beyond the cutoff `J^{1+γ₄/4}` ((14.32)). -/
lemma norm_refK_far (hwalk : QD.M9WalkClaim.Stmt) {cstar Eb : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hEb0 : 0 ≤ Eb) (hEb : Eb < 2) :
    ∃ Cw cw : ℝ, 0 ≤ Cw ∧ 0 < cw ∧ ∀ (J γ : ℝ) (n : ℕ), 1 ≤ J → 0 ≤ γ → ∀ Λ : Finset (Fin 3 → ℤ),
      IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ w : ℂ, |w.re| ≤ Eb → 0 ≤ w.im → w.im ≤ J ^ (-2 : ℝ) → ∀ x y : Λ,
        J ^ (1 + γ) < (supDist x.1 y.1 : ℝ) →
          ‖refK (walkMatrix c Λ) (timeOf J) w x y‖ ≤ Cw * Real.exp (-cw * J ^ γ) := by
  obtain ⟨C, c', hc', h⟩ := hwalk cstar hc0 hc1 Eb 2 hEb0 hEb one_le_two
  refine ⟨|C|, c', abs_nonneg _, hc', fun J γ n hJ hγ Λ hcube c hc hdeg w hw hw0 hw1 x y hxy => ?_⟩
  have hJ0 : 0 < J := by linarith
  have hJa : J ≤ J ^ (1 + γ) := by
    nth_rewrite 1 [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hJn : J ≤ (n : ℝ) := by
    have := QD.Lib.CubeDist.supDist_le_of_cube hcube x y
    linarith
  have hτ : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτs : 1 - timeOf J = J ^ (-2 : ℝ) := by
    unfold timeOf
    ring
  have hpow : ∀ t : ℝ, 0 < t → (t ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = t := by
    intro t ht
    rw [← Real.rpow_mul ht.le]
    norm_num
  have hlow : J / 2 ≤ heightLength (1 - timeOf J) w.im := by
    rw [hτs, heightLength, ← hpow (J / 2) (half_pos hJ0)]
    refine Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hτ0 hw0) ?_ (by norm_num)
    have e : (J / 2) ^ (-2 : ℝ) = 4 * J ^ (-2 : ℝ) := by
      have h2 : (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_two]
        norm_num
      rw [Real.div_rpow hJ0.le zero_le_two, h2, div_inv_eq_mul, mul_comm]
    rw [e]
    linarith
  have hhigh : heightLength (1 - timeOf J) w.im ≤ 2 * J := by
    refine le_trans ?_ (show J ≤ 2 * J by linarith)
    rw [hτs, heightLength]
    nth_rewrite 2 [← hpow J hJ0]
    exact Real.rpow_le_rpow_of_nonpos hτ0 (le_add_of_nonneg_right hw0) (by norm_num)
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J ≤ 1 := by linarith
  have hk := (h J n hJ hJn Λ hcube c hc hdeg).1 (timeOf J) w w false hs0 hs1 hw hw hw0 rfl hlow hhigh x y
  simp only [Bool.false_eq_true] at hk
  rw [ite_eq_right_of_eq_false _ _ (eq_false not_false), ← mscAt_def, ← refK_def] at hk
  refine hk.trans (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _))
  · refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ ?_))
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    rw [le_div_iff₀ hJ0, mul_comm, ← Real.rpow_one_add' hJ0.le (by linarith)]
    exact hxy.le

/-- The restrictions of (14.3) used here. -/
lemma params_facts {p : M9.Params} (hp : p.Admissible) (hqS : ∃ k : ℕ, p.qStar = k) :
    2 ≤ p.B ∧ 8 ≤ p.qMid ∧ 0 < p.γ₁ ∧ p.γ₁ ≤ 1 / 10000 ∧ 0 < p.γ₄ ∧ p.γ₄ ≤ 1 / 1000 := by
  obtain ⟨hν0, hν1, -, hb3, hq0, -, -, -, hqmid, hγ10, hγ1, -, hBmax, hγ40, hγ4⟩ := hp
  have hB : 2 ≤ p.B := by
    have h1 : 1000 * p.b₃ < p.B := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hBmax
    have h2 : (1 : ℝ) ≤ 26000 * 10 ^ 16 := by norm_num
    linarith
  have hq8 : 8 ≤ p.qMid := by
    obtain ⟨k, hk⟩ := hqS
    have h1 : (0 : ℝ) ≤ max p.qStar p.m := le_trans (hk ▸ k.cast_nonneg) (le_max_left _ _)
    have h2 : (10 : ℝ) ^ 13 * 1 ≤ 10 ^ 13 * (1 + max p.qStar p.m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have h3 : (8 : ℝ) ≤ 10 ^ 13 * 1 := by norm_num
    linarith
  have hγ1' : p.γ₁ ≤ 1 / 10000 := by
    have h1 : p.ν₀ ≤ 1 := hν1.trans (by norm_num)
    have h2 : (10 : ℝ) ^ (-6 : ℤ) * p.ν₀ ≤ 10 ^ (-6 : ℤ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (10 : ℝ) ^ (-6 : ℤ) * 1 ≤ 1 / 10000 := by norm_num
    exact hγ1.le.trans (h2.trans h3)
  have hγ4' : p.γ₄ ≤ 1 / 1000 := by
    have h1 := hγ4.le.trans (min_le_right _ _)
    have h2 : (10 : ℝ) ^ (-6 : ℤ) / 201 ≤ 1 / 1000 := by norm_num
    linarith
  exact ⟨hB, hq8, hγ10, hγ1', hγ40, hγ4'⟩

/-- The two radius pairs: `0 ≤ r₁ ≤ r₂`, `J ≤ r₂ ≤ J^{1+γ₄/4}`, and `k` old radii fit inside the new one. -/
lemma radius_facts {J γ r₁ r₂ : ℝ} {k : ℕ} (hJ : 1 ≤ J) (hγ : 0 < γ) (hk : (k : ℝ) ≤ J ^ (γ / 20))
    (hr : (r₁ = J ^ (1 + γ / 10) ∧ r₂ = J ^ (1 + γ / 5)) ∨ (r₁ = J ^ (1 + γ / 5) ∧ r₂ = J ^ (1 + γ / 4))) :
    0 ≤ r₁ ∧ r₁ ≤ r₂ ∧ J ≤ r₂ ∧ r₂ ≤ J ^ (1 + γ / 4) ∧ (k : ℝ) * r₁ ≤ r₂ := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have mono : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → J ^ e₁ ≤ J ^ e₂ := fun e₁ e₂ h => Real.rpow_le_rpow_of_exponent_le hJ h
  have self : ∀ e : ℝ, 1 ≤ e → J ≤ J ^ e := fun e he => by
    nth_rewrite 1 [← Real.rpow_one J]
    exact mono _ _ he
  have key : ∀ e₁ e₂ : ℝ, γ / 20 + e₁ ≤ e₂ → (k : ℝ) * J ^ e₁ ≤ J ^ e₂ := by
    intro e₁ e₂ he
    refine (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hJ0.le _)).trans ?_
    rw [← Real.rpow_add hJ0]
    exact mono _ _ he
  rcases hr with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · exact ⟨Real.rpow_nonneg hJ0.le _, mono _ _ (by linarith), self _ (by linarith), mono _ _ (by linarith),
      key _ _ (by linarith)⟩
  · exact ⟨Real.rpow_nonneg hJ0.le _, mono _ _ (by linarith), self _ (by linarith), le_rfl, key _ _ (by linarith)⟩

/-- On the empty cube every clause of the conclusion holds trivially. -/
lemma empty_case [IsEmpty Λ] {S : Matrix Λ Λ ℝ} {s E : ℝ} (hs : s < 1) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∃ g : Λ → ℂ, IsPositiveBranch H S s E g :=
  ⟨fun _ => 0, hs, ⟨isUnit_of_subsingleton _, fun x => isEmptyElim x⟩, fun x => isEmptyElim x,
    isUnit_of_subsingleton _⟩

lemma empty_tails [IsEmpty Λ] {r ε : ℝ} (hε : 0 ≤ ε) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : BlockTailsAtMost r ε G :=
  ⟨(Real.iSup_of_isEmpty _).trans_le hε, (Real.iSup_of_isEmpty _).trans_le hε⟩

lemma empty_disp [IsEmpty Λ] (τ η : ℝ) (i : Fin 3) (X K : Matrix Λ Λ ℂ) : displacementError τ η i X K = 0 := by
  unfold displacementError matOpNorm
  rw [show (Matrix.of fun x y : Λ => _) = (0 : Matrix Λ Λ ℂ) from Subsingleton.elim _ _, map_zero,
    norm_zero, mul_zero]

/-- **Lemma 14.19** from the inputs of its statement. -/
theorem proof : QD.Endnorm.Stmt → QD.M1Walk.Stmt → QD.Paramchange.Stmt → QD.Stability.Stmt →
    QD.M9MultiplierClaim.Stmt → QD.M9ProfileproductClaim.Stmt → QD.M9WalkClaim.Stmt → QD.M9Change.Stmt := by
  intro hend _ hpc _ hmult hprod hwalk a b ha hab hb cstar hc0 hc1
  set A : ℝ := max |a| |b| with hAdef
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hAI : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set Eb : ℝ := (14 + A) / 8 with hEbdef
  have hEb : Eb < 2 := by
    rw [hEbdef]
    linarith
  have hEb0 : 0 ≤ Eb := by
    rw [hEbdef]
    linarith
  obtain ⟨Cw, cw, hCw0, hcw, hfarK⟩ := norm_refK_far hwalk hc0 hc1 hEb0 hEb
  refine ⟨1, 0, fun Cpr Cbulk hCpr hCbulk => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp hqS _ _ _ _ _ Cemp _ _ _ _ C₁ Cpar N hC₁ => ?_⟩⟩
  obtain ⟨hB, hq8, hγ10, hγ1', hγ40, hγ4'⟩ := params_facts hp hqS
  have hCpr0 : 0 ≤ Cpr := by linarith
  set N' : ℝ := max N 100 with hN'def
  have hN'100 : 100 ≤ N' := le_max_right _ _
  have hN'0 : 0 ≤ N' := by linarith
  refine ⟨N' + 1, 2 * C₁, mul_pos two_pos hC₁, fun δ hδ => ?_⟩
  obtain ⟨Cpp, hCpp⟩ := hprod Cpr p.qMid (by linarith) (by linarith)
  obtain ⟨χ, hχ0, hχ1, hχone, Cψ, hCψ0, hψ⟩ := exists_cutoff hmult
  obtain ⟨h₀, hh₀⟩ := hpc (2 * |Cpar| + 1) (by positivity)
  set k : ℕ := ⌈(N' + 4) * p.B ^ 3 / 6⌉₊ with hkdef
  set C : Consts :=
    { h₀ := h₀, A := A, Eb := Eb, Cbulk := Cbulk, ρ := |Cpar|, C₁ := C₁, γ₁ := p.γ₁, γ₄ := p.γ₄, B := p.B,
      V := 54 * (Cpr * p.qMid) ^ (5 / 2 : ℝ), Cpp := |Cpp|, Cw := Cw, cw := cw, Cψ := Cψ,
      D := 1 + 2 * |Cpar| / mscFloor Eb ^ 5, δ := δ, k := k } with hCdef
  have hCgood : C.Good := ⟨hA2, hγ10.le, hγ1', hγ40, hγ4', hB, hcw, hδ⟩
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (eventually_large hCgood)
  have hlen : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num [Numbers.lengthExp])).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hlen.eventually_ge_atTop J₁))
  refine ⟨1 / 4, by norm_num, M₀, fun M hMM => ?_⟩
  intro c hc hdeg j J n hn Λ n' hcube hn' 𝒢 _ E hE H hH _ r₁ r₂ hr S s τ mOf Near Disp z₀ g₀ hz₀ hbr₀ G₀ hblock hpsd
    _ hXpp _ hdisp htail
  obtain ⟨hM, hJ₁M⟩ := hM₀ M hMM
  have hJJ : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J := lengthJ_zero_le (by linarith) j
  clear_value J
  have hL : Large C J := hJ₁ J (hJ₁M.trans hJJ)
  have hL0 : Large C (Real.exp ((M : ℝ) ^ Numbers.lengthExp)) := hJ₁ _ hJ₁M
  have hJ16 : 16 ≤ J := hL.h16
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hs : s = timeOf J := rfl
  have hτ : τ = J ^ (-2 : ℝ) := rfl
  have hS : S = walkMatrix c Λ := rfl
  have hτs : 1 - s = τ := by
    rw [hs, hτ]
    unfold timeOf
    ring
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hs1 : s < 1 := by linarith
  have hs0 : 0 ≤ s := by
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    linarith
  have hc0' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hbulkE : bulkEnlargement M p.B Cbulk j ≤ (2 - A) / 8 := by
    have h2 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2 := by
      have h16 := hL0.h16
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (by linarith)
    exact (bulkEnlargement_le hB hCbulk j h2).trans hL0.bulk
  have hρJ : Cpar * J ^ (-10 : ℝ) ≤ |Cpar| * J ^ (-10 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _)
  have h108 : |Cpar| * J ^ (-10 : ℝ) = |Cpar| * J ^ (-8 : ℝ) * τ := by
    rw [hτ, mul_assoc, ← Real.rpow_add hJ0]
    norm_num
  have hρτ : |Cpar| * J ^ (-10 : ℝ) ≤ τ := by
    rw [h108]
    exact mul_le_of_le_one_left hτ0.le hL.height
  have hτ1 : τ ≤ 1 := by linarith
  have hnear : ∀ w : ℂ, Near w → 0 ≤ w.im ∧ ‖w - E‖ ≤ |Cpar| * J ^ (-10 : ℝ) ∧ w.im ≤ τ ∧ w.im ≤ 1 ∧
      |w.re| ≤ Eb := by
    intro w hw
    have h1 : ‖w - E‖ ≤ |Cpar| * J ^ (-10 : ℝ) := hw.2.1.trans hρJ
    have h2 : w.im ≤ τ := by
      have := (Complex.abs_im_le_norm (w - E)).trans h1
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans (this.trans hρτ)
    exact ⟨hw.1, h1, h2, h2.trans hτ1, (abs_re_le_of_near hab hAI hE hbulkE hL.near hA2 h1).2⟩
  have hNearE : Near (E : ℂ) := by
    have h1 : 0 ≤ Cpar * J ^ (-10 : ℝ) := (norm_nonneg _).trans hz₀.2.1
    refine ⟨by simp, ?_, fun _ => rfl⟩
    rw [sub_self, norm_zero]
    exact h1
  cases isEmpty_or_nonempty Λ with
  | inl hΛ =>
    refine ⟨empty_case hs1 H, fun z g _ _ => ?_⟩
    refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      empty_tails (Real.rpow_nonneg n.cast_nonneg _) _, fun i => ?_⟩
    change |displacementError _ _ _ _ _ - displacementError _ _ _ _ _| ≤ δ
    rw [empty_disp, empty_disp, sub_zero, abs_zero]
    exact hδ.le
  | inr hΛ =>
    obtain ⟨hz0im, hz0E, hz0τ, hz01, hz0re⟩ := hnear z₀ hz₀
    have hX0 : tauOf J * ‖twoRes G₀ G₀ - walkKernel (walkMatrix c Λ) (timeOf J) (mscAt z₀) (mscAt z₀)‖ ≤ 1 / 4 := by
      rw [mscAt_def]
      exact hXpp
    have hR0 : 0 < C₁ * J ^ p.γ₁ := mul_pos hC₁ (Real.rpow_pos_of_pos hJ0 _)
    have hRinv : C₁⁻¹ * J ^ (-p.γ₁) = (C₁ * J ^ p.γ₁)⁻¹ := by
      rw [Real.rpow_neg hJ0.le, mul_inv]
    have hpsd₀ : ∀ x : Λ, (matImPart (block G₀ x x) - (((C₁ * J ^ p.γ₁)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
      intro x
      rw [← hRinv]
      exact hpsd x
    have hold := old_conditions (C := C) (Cpr := Cpr) (q := p.qMid) hend hL hEb hC₁ hCpr0 (by linarith) hc0 hc1
      hc hdeg hM hcube hn' hn hH hz0re hz0im hz01 hbr₀ (G := G₀) rfl hblock hpsd₀ hX0
    obtain ⟨hU, hGlt, hIlt, hTlt⟩ := hold
    have h10 : 0 ≤ (2 * |Cpar| + 1) * J ^ (-10 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hJ0.le _)
    have hρ10 : |Cpar| * J ^ (-10 : ℝ) ≤ (2 * |Cpar| + 1) * J ^ (-10 : ℝ) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg Cpar; linarith) (Real.rpow_nonneg hJ0.le _)
    have hz0b : z₀.im ≤ (2 * |Cpar| + 1) * J ^ (-10 : ℝ) := by
      have := (Complex.abs_im_le_norm (z₀ - E)).trans hz0E
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans (this.trans hρ10)
    have hstep : ∀ z : ℂ, Near z → ‖z - z₀‖ ≤ 2 * |Cpar| * J ^ (-10 : ℝ) := by
      intro z hz
      have h1 := (hnear z hz).2.1
      have h2 := norm_sub_le_norm_sub_add_norm_sub z (E : ℂ) z₀
      rw [norm_sub_rev (E : ℂ)] at h2
      linarith
    have hpcz := fun (z : ℂ) (hz : Near z) =>
      have hzb : z.im ≤ (2 * |Cpar| + 1) * J ^ (-10 : ℝ) := by
        have := (Complex.abs_im_le_norm (z - E)).trans (hnear z hz).2.1
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact (le_abs_self _).trans (this.trans hρ10)
      have hzz : ‖z - z₀‖ ≤ (2 * |Cpar| + 1) * J ^ (-10 : ℝ) :=
        (hstep z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hJ0.le _))
      have hold' : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G₀ G₀ * cplx S)) ∧
          (z₀.im = 0 → (∀ x y, matOpNorm (block G₀ x y) < J ^ (0.001 : ℝ)) ∧
            (∀ x, matOpNorm (matImPart (block G₀ x x))⁻¹ < J ^ (0.001 : ℝ)) ∧
            normInfInf (traceSolve S s G₀) < J ^ (0.001 : ℝ)) ∧
          (0 < z₀.im → (∀ x y, matOpNorm (block G₀ x y) ≤ J ^ (0.001 : ℝ)) ∧
            (∀ x, matOpNorm (matImPart (block G₀ x x))⁻¹ ≤ J ^ (0.001 : ℝ)) ∧
            normInfInf (traceSolve S s G₀) ≤ J ^ (0.001 : ℝ)) :=
        ⟨hU, fun _ => ⟨hGlt, hIlt, hTlt⟩,
          fun _ => ⟨fun x y => (hGlt x y).le, fun x => (hIlt x).le, hTlt.le⟩⟩
      hh₀ J hL.h0 cstar hc0 hc1 n' Λ hcube c hc hdeg M hM H hH z₀ z₀ z z g₀ g₀ hz0im hz0b hz0im hz0b hz.1 hzb
        hz.1 hzb hzz hzz hbr₀ hbr₀ hold' hold'
    constructor
    · obtain ⟨g, hg⟩ := (hpcz E hNearE).1
      rcases hg with h | ⟨-, h⟩
      · exact absurd h.1 (by simp)
      · exact ⟨g, h⟩
    intro z g hz hbr
    obtain ⟨hzim, hzE, hzτ, hz1, hzre⟩ := hnear z hz
    obtain ⟨h1, -, h5, -, hXX⟩ := (hpcz z hz).2.2 g g hbr hbr
    intro G
    have hX5 : ‖twoRes G Gᴴ - twoRes G₀ G₀ᴴ‖ ≤ J ^ (-5 : ℝ) := by
      refine le_trans ?_ (hXX true false)
      have hinf : ∀ Y : Matrix Λ Λ ℂ, 0 ≤ normInfInf Y := fun Y =>
        (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
          (Finset.le_sup' (fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ (Classical.arbitrary Λ)))
      have hone : ∀ Y : Matrix Λ Λ ℂ, 0 ≤ normOneOne Y := fun Y =>
        (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
          (Finset.le_sup' (fun j => ∑ i, ‖Y i j‖) (Finset.mem_univ (Classical.arbitrary Λ)))
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hinf _)) (hone _)
    have hgg : ∀ x, ‖g x - g₀ x‖ ≤ J ^ (-7 : ℝ) := fun x =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (h1 x x x)
    have hGG : ∀ x : Λ, ‖block G x x - block G₀ x x‖ ≤ J ^ (-7 : ℝ) := fun x =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h1 x x x)
    set f := diagChange (walkMatrix c Λ) (timeOf J) z z₀ g g₀ with hfdef
    have hf : ∀ u, ‖f u‖ ≤ (2 * |Cpar| + 1) * J ^ (-9 : ℝ) := by
      intro u
      refine (norm_diagChange_le hc0' hdeg hs1.le hgg u).trans ?_
      have e : (1 - timeOf J) * J ^ (-7 : ℝ) = J ^ (-9 : ℝ) := by
        change (1 - s) * _ = _
        rw [hτs, hτ, ← Real.rpow_add hJ0]
        norm_num
      have h9 : J ^ (-10 : ℝ) ≤ J ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 := (hstep z hz).trans (mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * |Cpar| by positivity))
      rw [e]
      linarith
    obtain ⟨hr₁0, hr₁a, hJr₂, hr₂a, hkr⟩ := radius_facts hJ1 hγ40 hL.iter hr
    obtain ⟨hprofile, hlower, htrow, htcol⟩ := blocks_step (C := C) (Cpr := Cpr) (q := p.qMid) (N := N') (G := G)
      (G₀ := G₀) (f := f) hL hcube hn' hn (show 1 ≤ p.B by linarith) hC₁ (abs_nonneg _) (abs_nonneg _) hCpr hq8 rfl
      (fun x u y => (hCpp J hJ0 x u y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) (profile_pos hCpr0 (by linarith) hJ0.le _ _).le) (add_nonneg
        (profile_pos hCpr0 (by linarith) hJ0.le _ _).le (profile_pos hCpr0 (by linarith) hJ0.le _ _).le)))
      hN'0 hf (resolvent_identity (solves_of_branch hbr).1 (solves_of_branch hbr₀).1) hblock hpsd₀ hGG hr₁0 hJr₂ hkr
      (Nat.le_ceil _) htail
    have hn1 : 1 ≤ (n : ℝ) := by
      have x := Classical.arbitrary Λ
      have h1 : 0 < n' := by
        have h2 : 0 < Fintype.card Λ := Fintype.card_pos_iff.2 ⟨x⟩
        rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hcube] at h2
        exact Nat.pos_of_ne_zero fun h => by simp [h] at h2
      exact_mod_cast h1.trans_le hn'
    have hnN : (n : ℝ) ^ (-N') ≤ (n : ℝ) ^ (-N) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left _ _))
    refine ⟨fun x y => ?_, fun x => ?_, ⟨?_, ?_⟩, fun i => ?_⟩
    · refine (hprofile x y).trans_eq ?_
      change 2 * (C₁ * J ^ p.γ₁) * _ = 2 * C₁ * J ^ p.γ₁ * _
      ring
    · have e : (2 * C₁)⁻¹ * J ^ (-p.γ₁) = (C₁ * J ^ p.γ₁)⁻¹ / 2 := by
        rw [Real.rpow_neg hJ0.le, mul_inv, mul_inv, div_eq_inv_mul]
        ring
      rw [e]
      exact hlower x
    · exact Real.iSup_le (fun x => (htrow x).trans hnN) (Real.rpow_nonneg n.cast_nonneg _)
    · exact Real.iSup_le (fun y => (htcol y).trans hnN) (Real.rpow_nonneg n.cast_nonneg _)
    · change |displacementError τ z.im i (twoRes G Gᴴ) (walkKernel S s (mOf z) (conj (mOf z))) -
        displacementError τ z₀.im i (twoRes G₀ G₀ᴴ) (walkKernel S s (mOf z₀) (conj (mOf z₀)))| ≤ δ
      have hmOf : ∀ w, mOf w = mscAt w := fun w => (mscAt_def w).symm
      have hK : ∀ w, walkKernel S s (mOf w) (conj (mOf w)) = refK (walkMatrix c Λ) (timeOf J) w := fun w => by
        rw [hmOf, refK_def]
      rw [hK, hK]
      have hn0N : (n : ℝ) ^ (-(N' + 1)) ≤ (n : ℝ) ^ (-N') := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hrow₀ : ∀ x : Λ, ∑ y with r₁ < (supDist x.1 y.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-N') := fun x =>
        le_trans (le_ciSup (f := fun x : Λ => ∑ y ∈ Finset.univ.filter (fun y : Λ => r₁ < (supDist x.1 y.1 : ℝ)),
          matOpNorm (block G₀ x y)) (Set.finite_range _).bddAbove x) (htail.1.trans hn0N)
      have hcol₀ : ∀ y : Λ, ∑ x with r₁ < (supDist x.1 y.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-N') := fun y =>
        le_trans (le_ciSup (f := fun y : Λ => ∑ x ∈ Finset.univ.filter (fun x : Λ => r₁ < (supDist x.1 y.1 : ℝ)),
          matOpNorm (block G₀ x y)) (Set.finite_range _).bddAbove y) (htail.2.trans hn0N)
      have hKe : ∀ w : ℂ, |w.re| ≤ Eb → 0 ≤ w.im → w.im ≤ τ → ∀ x y : Λ,
          J ^ (1 + p.γ₄ / 4) < (supDist x.1 y.1 : ℝ) →
            ‖refK (walkMatrix c Λ) (timeOf J) w x y‖ ≤ Cw * Real.exp (-cw * J ^ (p.γ₄ / 4)) := fun w h1 h2 h3 =>
        hfarK J (p.γ₄ / 4) n' hJ1 (by linarith) Λ hcube c hc hdeg w h1 h2 h3
      have hKK := norm_refK_change_le (Λ := Λ) hEb0 hEb hJ1 (abs_nonneg Cpar) hzre hzim hz1 hz0re hz0im hz01
        (hstep z hz) hc0' hdeg
      have hYn : ‖(twoRes G Gᴴ - refK (walkMatrix c Λ) (timeOf J) z) -
          (twoRes G₀ G₀ᴴ - refK (walkMatrix c Λ) (timeOf J) z₀)‖ ≤
            (1 + 2 * |Cpar| / mscFloor Eb ^ 5) * J ^ (-5 : ℝ) := by
        rw [sub_sub_sub_comm, add_mul, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add hX5 hKK)
      have hu : ∀ w : ℂ, ‖w - E‖ ≤ |Cpar| * J ^ (-10 : ℝ) → w.im ≤ |Cpar| * J ^ (-10 : ℝ) := by
        intro w hw
        have := (Complex.abs_im_le_norm (w - E)).trans hw
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact (le_abs_self _).trans this
      rw [hτ]
      exact disp_persist (C := C) hL hcube hn' hn hn1 hM hN'100 hCw0 hCψ0 (abs_nonneg _) hr₁a hr₂a
        htrow htcol hrow₀ hcol₀
        (fun x y h => ⟨hKe z hzre hzim hzτ x y h, hKe z₀ hz0re hz0im hz0τ x y h⟩) hYn i hχ0 hχ1 hχone
        (fun Y => hψ Λ _ i Y (Real.rpow_pos_of_pos hJ0 _)) hzim (hu z hzE) hz0im (hu z₀ hz0E) (by
            change displacementError (J ^ (-2 : ℝ)) z₀.im i _ _ ≤ C₁
            rw [← hτ, ← hK]
            exact hdisp i)

end QD.M9Change
