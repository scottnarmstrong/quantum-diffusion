module

public import QD.Proofs.M8Square.Final
public import QD.Proofs.M8Square.GridSet
public import QD.Proofs.M8Square.JumpPath
public import QD.Proofs.M8Square.JumpExp
public import QD.Lib.RangeOne

/-!
# Lemma 13.10, item (3'): the expected jump on the grid (`jump_claim`)

proof of Lemma 13.10. For a grid of the statement's objects (`GridIdent`), at a grid point `a_{k+1}`
after the start of the stop of `j`: on `E_{k+1}` off `N₀` the stop of stretch `k` is its end, so the previous value
`y_{j,k}` and the values `w_{i,k}(a_{k+1})` inside stretch `k` are the left values `φ_i(a_{k+1}, comparisonPathLeft)`
(`w_eq_left`). Where a right branch for `j` exists, `x_{j,k+1}` is the right value and `abs_jump_le` (with `jump_at`'s
conclusion `JumpHyp`) bounds the jump linearly in the left masses `b_i ≤ φ_i = w_{i,k}(a_{k+1})`; elsewhere `x = y` and the
jump is `0` (`abs_jump_le_w`). Taking expectations (`integral_abs_jump_le`, every `E[1_{E'_k} w_{i,k}(a_{k+1})]` is an
element of `Vset`, hence `≤ B`) and `jump_coeff_le` with `B' = (1 + C_f⁻¹)B` give `JumpPart` (`jump_claim`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.M8SquareShared

variable {d : Det} {X : Setting d} {G : GridPart X.P'} {Kc : DriftConsts} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω}

lemma GridIdent.a_lt_one (hI : GridIdent X G Kc ρ N₀) (i : ℕ) : (G.a i : ℝ) < 1 := by
  have hn := hI.num
  have hL1 : 1 ≤ d.ℓin := by linarith [hn.hL₀, hn.hL]
  rw [hI.aT]
  exact (grid_gridSet_Icc hL1 hn.hs₀F.le i).2.trans_lt hn.hsF1

lemma GridIdent.w_nonneg (hI : GridIdent X G Kc ρ N₀) {j : ℕ} (hj : j ≤ d.jfin) (k : ℕ) (u : ℝ≥0) (hu : (u : ℝ) < 1)
    (ω : X.Ω) : 0 ≤ G.w j k u ω := by
  rw [hI.w j hj]
  split_ifs
  · exact stretchVal_nonneg _ _ hI.num.hCf.le _ (by linarith [hI.num.hη j]) _
  · exact le_rfl

/-- On `E_{k+1}` off `N₀`, the value inside stretch `k` at its end is the left value at `a_{k+1}`. -/
lemma GridIdent.w_eq_left (hI : GridIdent X G Kc ρ N₀) {j : ℕ} (hj : j ≤ d.jfin) (k : ℕ) (hk : k < G.K) {ω : X.Ω} (hE : ω ∈ G.E (k + 1))
    (hN : ω ∉ N₀) :
    G.w j k (G.a (k + 1)) ω =
      d.val Kc.Cf j (G.a (k + 1)) (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a (k + 1))) := by
  have hρ := hI.ρE k ω hE hN
  have hm : G.a k ≤ G.a (k + 1) := hI.mono (Nat.le_succ k)
  rw [← hI.left j hj k ω hk hE hN, hI.y, hI.z j hj, hI.w j hj, hρ, min_self, max_eq_right hm]
  simp only [hm, le_refl, and_self, ↓reduceIte]

/-- **The pathwise jump at `a_{k+1}`**, bounded by the values `w_{i,k}(a_{k+1})` inside stretch `k`. -/
lemma GridIdent.abs_jump_le_w (hI : GridIdent X G Kc ρ N₀) (hJH : JumpHyp d) {j k : ℕ} (hj : j ≤ d.jfin)
    (hk : k < G.K) {ω : X.Ω} (hE : ω ∈ G.E (k + 1)) (hN : ω ∉ N₀) :
    |G.x j (k + 1) ω - G.y j k ω| ≤ (2 + 4 * Kc.Cf) * d.ℓin ^ (-900 : ℝ) *
      (2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 * (Finset.Icc j d.jfin).card *
        ∑ i ∈ Finset.Icc j d.jfin, G.w i k (G.a (k + 1)) ω + (1 + Kc.Cf⁻¹) * G.w j k (G.a (k + 1)) ω) := by
  have hn := hI.num
  have hCf := hn.hCf
  have hL1 : 1 ≤ d.ℓin := by linarith [hn.hL₀, hn.hL]
  have hR0 : 0 ≤ M8.radius d.ℓin := zero_le_one.trans hn.hR
  have hn0 : 0 ≤ d.nobs := Nat.cast_nonneg _
  set t := G.a (k + 1) with ht_def
  have ht1 : (t : ℝ) < 1 := hI.a_lt_one (k + 1)
  have htη : ∀ i, 0 < 1 - (t : ℝ) + M8.eta d.ℓ i := fun i => by linarith [hn.hη i]
  have htI := grid_gridSet_Icc (d := d) hL1 hn.hs₀F.le (k + 1)
  rw [← hI.aT] at htI
  have hw0 : ∀ i ∈ Finset.Icc j d.jfin, 0 ≤ G.w i k t ω := fun i hi => hI.w_nonneg (Finset.mem_Icc.1 hi).2 k t ht1 ω
  have hwj : 0 ≤ G.w j k t ω := hw0 j (Finset.mem_Icc.2 ⟨le_rfl, hj⟩)
  have hκ : 0 ≤ (2 + 4 * Kc.Cf) * d.ℓin ^ (-900 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hc₁ : 0 ≤ 8 * (2 * M8.radius d.ℓin) ^ 2 * ((Finset.Icc j d.jfin).card : ℝ) := by positivity
  have hrhs : 0 ≤ 2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 * (Finset.Icc j d.jfin).card *
      ∑ i ∈ Finset.Icc j d.jfin, G.w i k t ω + (1 + Kc.Cf⁻¹) * G.w j k t ω := by
    have := Finset.sum_nonneg fun i (hi : i ∈ Finset.Icc j d.jfin) => hw0 i hi
    positivity
  rw [hI.x j hj, hI.left j hj k ω hk hE hN]
  unfold Setting.xval
  split_ifs with hbr
  · set Hl := M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t
    have hJ := abs_jump_le (S := walkMatrix d.c d.Λ) rfl (X.hrule ω) hL1 hn0 hR0 hCf.le hj (htη j) hn.hη
      (fun _ => hbr) (fun hct hRR gl gr hgl hgr => hJH (X.Hhat ω) (fun u => X.Hdot u ω) (X.Ytilde ω) (X.g₀ ω)
        (fun u => ⟨isHermitian_hermitianBM _ _ _ ω,
          QD.Lib.RangeOne.isRangeOne_sum_direction _ fun ι => X.What ι.toLattice _ ω⟩)
        (fun u => X.hLaw.2.2.2.1 u ω) (X.hrule ω) t hct htI.1 htI.2 hRR j hj gl gr hgl hgr)
    have hsel : ∀ i ≤ d.jfin, selMass d.c d.Λobs d.E d.ℓ t Hl i + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl i =
        G.w i k t ω := fun i hi => by
      rw [hI.w_eq_left hi k hk hE hN, Det.val, stretchVal_eq d.c d.Λobs Kc.Cf d.E d.ℓ i (htη i)]
    have hm0 : ∀ i, 0 ≤ selMass d.c d.Λobs d.E d.ℓ t Hl i := fun i => boxdataMass_nonneg _ _
    have hq0 : ∀ i, 0 ≤ selQf d.c d.Λobs d.E d.ℓ t Hl i := fun i => zero_le_boxdataQf _ _ _
    have hmw : ∀ i ≤ d.jfin, selMass d.c d.Λobs d.E d.ℓ t Hl i ≤ G.w i k t ω := fun i hi => by
      rw [← hsel i hi]
      nlinarith [hq0 i]
    have hjw : selMass d.c d.Λobs d.E d.ℓ t Hl j + selQf d.c d.Λobs d.E d.ℓ t Hl j ≤
        (1 + Kc.Cf⁻¹) * G.w j k t ω := by
      rw [← hsel j hj]
      have hm := hm0 j
      have hinv : Kc.Cf⁻¹ * Kc.Cf = 1 := inv_mul_cancel₀ hCf.ne'
      have : (1 + Kc.Cf⁻¹) * (selMass d.c d.Λobs d.E d.ℓ t Hl j + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl j) =
          selMass d.c d.Λobs d.E d.ℓ t Hl j + selQf d.c d.Λobs d.E d.ℓ t Hl j +
            (Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl j + Kc.Cf⁻¹ * selMass d.c d.Λobs d.E d.ℓ t Hl j) := by
        linear_combination (selQf d.c d.Λobs d.E d.ℓ t Hl j) * hinv
      rw [this]
      have : 0 ≤ Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl j + Kc.Cf⁻¹ * selMass d.c d.Λobs d.E d.ℓ t Hl j := by
        have := hq0 j
        positivity
      linarith
    refine hJ.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    have hs : ∑ i ∈ Finset.Icc j d.jfin, selMass d.c d.Λobs d.E d.ℓ t Hl i ≤ ∑ i ∈ Finset.Icc j d.jfin, G.w i k t ω :=
      Finset.sum_le_sum fun i hi => hmw i (Finset.mem_Icc.1 hi).2
    have := mul_le_mul_of_nonneg_left hs hc₁
    linarith
  · rw [sub_self, abs_zero]
    exact mul_nonneg hκ hrhs

/-- **The expected jump** (`JumpPart`) for every grid of the statement's objects. -/
theorem GridIdent.jumpPart (hI : GridIdent X G Kc ρ N₀) (hJH : JumpHyp d) : JumpPart G := by
  have := X.isProbabilityMeasure_P'
  have hn := hI.num
  have hCf := hn.hCf
  have hL1 : 1 ≤ d.ℓin := by linarith [hn.hL₀, hn.hL]
  have hR0 : 0 ≤ M8.radius d.ℓin := zero_le_one.trans hn.hR
  intro B hB0 hV j hj i hi0 hiK
  rw [hI.jf] at hj
  cases i with
  | zero =>
    refine le_of_eq_of_le ?_ (mul_nonneg G.hε (add_nonneg G.hn5 hB0))
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ G.E 0 <;> simp [hω, prevVal]
  | succ k =>
  set s := Finset.Icc j d.jfin
  set t := G.a (k + 1)
  set Cf := Kc.Cf
  set B' := (1 + Cf⁻¹) * B
  have hkK : k < G.K := by omega
  have ht1 : (t : ℝ) < 1 := hI.a_lt_one (k + 1)
  have hw0 : ∀ i ∈ s, ∀ ω, 0 ≤ G.w i k t ω := fun i hi ω => hI.w_nonneg (Finset.mem_Icc.1 hi).2 k t ht1 ω
  have hBB' : B ≤ B' := le_mul_of_one_le_left hB0 (by have h : 0 ≤ Cf⁻¹ := inv_nonneg.2 hCf.le; linarith)
  have hB'0 : 0 ≤ B' := hB0.trans hBB'
  set J : X.Ω → ℝ := (G.E (k + 1)).indicator fun ω => |G.x j (k + 1) ω - prevVal (G.x j) (G.y j) (k + 1) ω|
  have hJ0 : ∀ ω, 0 ≤ J ω := fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω
  have hint : ∀ i, Integrable ((G.E' k).indicator (G.w i k t)) X.P' := fun i => G.hw i k t hkK
  have hbs : ∀ i ∈ s, ∫ ω, (G.E' k).indicator (G.w i k t) ω ∂X.P' ≤ B' := fun i hi =>
    (hV _ ⟨i, by rw [hI.jf]; exact (Finset.mem_Icc.1 hi).2, k, hkK, t, ⟨hI.mono (Nat.le_succ k), le_rfl⟩, rfl⟩).trans
      hBB'
  have hbQ : ∫ ω, (1 + Cf⁻¹) * (G.E' k).indicator (G.w j k t) ω ∂X.P' ≤ B' := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (hV _ ⟨j, by rw [hI.jf]; exact hj, k, hkK, t, ⟨hI.mono (Nat.le_succ k), le_rfl⟩, rfl⟩) (by positivity)
  have hpath : ∀ᵐ ω ∂X.P', |J ω| ≤ (2 + 4 * Cf) * d.ℓin ^ (-900 : ℝ) * (2 * d.ℓin ^ 24 * d.nobs ^ 3 +
      8 * (2 * M8.radius d.ℓin) ^ 2 * s.card * ∑ i ∈ s, (G.E' k).indicator (G.w i k t) ω +
        (1 + Cf⁻¹) * (G.E' k).indicator (G.w j k t) ω) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hI.hN₀] with ω hω
    rw [abs_of_nonneg (hJ0 ω)]
    by_cases hE : ω ∈ G.E (k + 1)
    · have hE' := G.hnext k hE
      simp only [J, Set.indicator_of_mem hE, Set.indicator_of_mem hE']
      exact hI.abs_jump_le_w hJH hj hkK hE hω
    · simp only [J, Set.indicator_of_notMem hE]
      have h1 : ∀ i ∈ s, 0 ≤ (G.E' k).indicator (G.w i k t) ω := fun i hi =>
        Set.indicator_nonneg (fun ω _ => hw0 i hi ω) ω
      have h2 := Finset.sum_nonneg fun i (hi : i ∈ s) => h1 i hi
      have h3 := h1 j (Finset.mem_Icc.2 ⟨le_rfl, hj⟩)
      have : 0 ≤ (2 + 4 * Cf) * d.ℓin ^ (-900 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
      positivity
  have hle := integral_abs_jump_le (P := X.P') (J := J) (bs := fun i => (G.E' k).indicator (G.w i k t))
    (bQ := fun ω => (1 + Cf⁻¹) * (G.E' k).indicator (G.w j k t) ω)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) (by positivity)
    (G.hl j (k + 1) hiK).aestronglyMeasurable hpath (fun i _ => hint i) ((hint j).const_mul _) hbs hbQ
  have hcoef := jump_coeff_le (ℓ := d.ℓin) (C := Cf) (ρ := 2 * M8.radius d.ℓin) (n := d.nobs) (k := s.card)
    (B := B') (by linarith [hn.hL₀, hn.hL]) hn.hCfL (by positivity) hn.hRL (Nat.cast_nonneg _)
    (by
      have : (s.card : ℝ) ≤ d.jfin + 1 := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : d.jfin + 1 - j ≤ d.jfin + 1)
      linarith [hn.hjL])
    hn.hn1 hB'0
  have e : (fun ω => |J ω|) = J := funext fun ω => abs_of_nonneg (hJ0 ω)
  rw [e] at hle
  change ∫ ω, J ω ∂X.P' ≤ G.ε * (G.n5 + B)
  rw [hI.ε, hI.n5]
  have h800 : 0 ≤ d.ℓin ^ (-800 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hn5 : 0 ≤ d.nobs ^ 5 := by have : (0 : ℝ) ≤ d.nobs := Nat.cast_nonneg _; positivity
  have hfin : d.ℓin ^ (-800 : ℝ) * (d.nobs ^ 5 + B') ≤ (1 + Cf⁻¹) * d.ℓin ^ (-800 : ℝ) * (d.nobs ^ 5 + B) := by
    have : 0 ≤ Cf⁻¹ * d.nobs ^ 5 := by positivity
    have : d.ℓin ^ (-800 : ℝ) * (d.nobs ^ 5 + B') + d.ℓin ^ (-800 : ℝ) * (Cf⁻¹ * d.nobs ^ 5) =
        (1 + Cf⁻¹) * d.ℓin ^ (-800 : ℝ) * (d.nobs ^ 5 + B) := by ring
    nlinarith
  linarith

/-- **(Jump)** `jump_claim`: the expected jump for every grid of the statement's objects. -/
theorem jump_claim : JumpClaim FullHyp := fun _ hQ _ _ _ _ _ hI => hI.jumpPart hQ.2.1

end QD.M8Square
