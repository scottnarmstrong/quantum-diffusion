module

public import QD.Proofs.Narrow.Good
public import QD.Lib.LagPowers
public import QD.Lib.L1Prefix
public import QD.Lib.BoundaryLevels
public import QD.Lib.AnnealedLaw
public import QD.Lib.M9CellsShared
public import QD.Statements.M10.PBoundary
public import QD.Statements.Exist.ExistLevel

/-!
# Proposition 21.4: the boundary comparison with high probability

Proposition 15.2 with the outer interval `[(a₀-2)/2, (b₀+2)/2]` and the inner interval `[a₀, b₀]`, at the confidence
`D = 1200B`,
about each source `|x| ≤ C_supp r`, at the level `J` of `r`: the `≤ (2C_supp r + 1)³` failure probabilities `CD J^{-1200B}` add
up to `C r^{-3}` since `r < J^{200B}`. On the complement and for good matrices the matrix lies in the Borel set
`goodHeight`, which is then integrated against the conditional law (H).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

namespace QD.Narrow

open QD.Lib.GoodHamSet QD.Lib.ResolventLimit

/-- **The boundary comparison at the level of `r`**: below the height `η_J` the blocks between sites of norm `≤ C_supp r`
move by at most `M e₀ J^{-1/4}`, at the energies of `[a, b]`, for every calculus. -/
def HeightEv (B e₀ Csupp a b : ℝ) (M r : ℕ) (_ : Cond) (H : Mat M) : Prop :=
  ∀ j : ℕ, IsLevelOf M B r j → ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp H).closure Φ →
    ∀ E ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
    ∀ q ∈ Set.Ioc 0 (etaOf (lengthJ M B j)),
      ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf (lengthJ M B j) : ℂ) * Complex.I) x y‖ ≤
        M * (e₀ * lengthJ M B j ^ (-(1 / 4 : ℝ)))

/-- **The boundary comparison holds with high probability** under assumption (H), with the constants of Proposition
15.2. -/
theorem holdsWHP_height (hPB : QD.PBoundary.Stmt) (hSA : SelfAdjointResolvent.Stmt) (hLev : QD.ExistLevel.Stmt)
    {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) {a₀ b₀ : ℝ} (ha₀ : -2 < a₀)
    (hab : a₀ ≤ b₀) (hb₀ : b₀ < 2) :
    QD.Lib.L1Prefix.L1 fun p => ∃ e₀ : ℝ, 0 ≤ e₀ ∧ ∀ Csupp : ℝ, 0 < Csupp →
      HoldsWHP (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
        (HeightEv p.B e₀ Csupp a₀ b₀) := by
  obtain ⟨hμ, hc0, hc1, -, -, -, hell⟩ := hlaw
  obtain ⟨ν, γ, hν, hγ, Ce, qs, m0, h⟩ := hPB cstar hc0 hc1 ((a₀ - 2) / 2) a₀ b₀ ((b₀ + 2) / 2)
    (by linarith only [ha₀]) (by linarith only [ha₀]) hab (by linarith only [hb₀]) (by linarith only [hb₀])
  unfold QD.Lib.L1Prefix.L1
  refine ⟨ν, γ, hν, hγ, Ce, qs, m0, fun p hp hk h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ?_⟩
  have h' := h p hp hk h2 h3 h4 hpν hpγ Cemp hC hq hqm hm
  dsimp only at h'
  obtain ⟨C, Ccut, ccut, -, -, hD⟩ := h'
  have hB2 : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hk).2.2.2.1
  have hB1 : 1 < p.B := by linarith only [hB2]
  refine ⟨max C 0, le_max_right _ _, fun Csupp hCs => ?_⟩
  obtain ⟨M₀, CD, Cb, hM⟩ := hD (1200 * p.B) (by positivity)
  refine ⟨max M₀ 1, fun M hM' => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM'
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM'
  have hmono := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le
  set CD' : ℝ := max CD 0 with hCD'
  set K : ℝ := max (lengthJ M p.B 0 ^ (200 : ℝ)) (max 1 (CD' * 2 * (2 * Csupp + 1) ^ 3)) with hK
  refine ⟨K, fun Ω _ P c H ⟨_, hmap, hH⟩ r hr => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrK : CD' * 2 * (2 * Csupp + 1) ^ 3 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr3 : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg r) _
  by_cases hlev : ∃ j, IsLevelOf M p.B r j
  swap
  · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
    exact hω fun j hj => absurd ⟨j, hj⟩ hlev
  obtain ⟨j, hj⟩ := hlev
  have hr0 : lengthJ M p.B 0 ^ (200 : ℝ) ≤ r :=
    (Real.rpow_le_rpow (zero_le_one.trans (hmono.2 0)) (hmono.1 (Nat.zero_le j)) (by norm_num)).trans hj.1
  obtain ⟨j₁, -, hj₁⟩ := hLev M p.B hM1 hB1 r hr0
  have hju : ∀ j', IsLevelOf M p.B r j' → j' = j := fun j' hj' => (hj₁ j' hj').trans (hj₁ j hj).symm
  set J : ℝ := lengthJ M p.B j with hJ
  have hJ1 : 1 ≤ J := hmono.2 j
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ1
  set η : ℝ := etaOf J with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hJ0 _
  set e : ℝ := max C 0 * J ^ (-(1 / 4 : ℝ)) with he
  have he0 : 0 ≤ e := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hJ0.le _)
  obtain ⟨S, hS, hScard⟩ := QD.Lib.LagPowers.exists_sites (mul_nonneg hCs.le (Nat.cast_nonneg r))
  obtain ⟨s, hs⟩ := exists_heightGrid a₀ b₀ η
  have hTm := measurableSet_goodHeight (M := M) hη0 hs S e
  -- the failure lies outside the Borel set
  have hsub : {ω | ¬ HeightEv p.B (max C 0) Csupp a₀ b₀ M r (c ω) (H ω)} ⊆ H ⁻¹' (goodHeight M S s η e)ᶜ := by
    intro ω hω hmem
    refine hω fun j' hj' Φ hΦ E hE x y hx hy q hq => ?_
    obtain rfl := hju j' hj'
    exact block_sub_le_of_mem hSA hη0 he0 hs hmem hΦ (hS x hx) (hS y hy) hE hq
  refine (measure_mono hsub).trans ?_
  rw [QD.Lib.AnnealedLaw.measure_preimage_eq_mixture hH hTm.compl, hmap]
  -- the law at a fixed admissible field
  have hfix : ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      hamLaw M cf (goodHeight M S s η e)ᶜ ≤ ENNReal.ofReal (K * (r : ℝ) ^ (-3 : ℝ)) := by
    intro cf hcf hdeg
    have hc0' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
    refine (hamLaw_compl_goodHeight_le hc0' hdeg hη0 hs S (q := CD' * J ^ (-(1200 * p.B))) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro Ω' mΩ' P' ℱ W hW x _
      refine (measure_mono ?_).trans ((hM M hM0 cf hcf hdeg Ω' mΩ' P' ℱ W hW j x).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0.le _))))
      intro ω hω hev
      refine hω fun Φ hΦ y E hE q hq => ?_
      have hE' : E ∈ Set.Icc ((a₀ - 2) / 2) ((b₀ + 2) / 2) :=
        ⟨by linarith only [hE.1, ha₀], by linarith only [hE.2, hb₀]⟩
      have h1 := (((hev.2 Φ hΦ).2.1 E hE' y).2.2.1 q hq.1 hq.2).2
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0.le _))
    · have hE : (r : ℝ) ≤ J ^ (200 * p.B) := hj.2.le
      have hcount := QD.Lib.LagPowers.count_le (n := 1200 * p.B) (S := (S.card : ℝ)) (CD := CD') hr1 hJ0 hE hCs
        (le_max_right _ _) hScard (by ring)
      have h2 : (S.card : ℝ) * (CD' * J ^ (-(1200 * p.B))) ≤ S.card * (CD' * (2 * J ^ (-(1200 * p.B)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (Nat.cast_nonneg _)
        linarith only [Real.rpow_nonneg hJ0.le (-(1200 * p.B))]
      refine h2.trans (hcount.trans (mul_le_mul_of_nonneg_right ?_ hr3))
      exact (le_max_right _ _).trans (le_max_right _ _)
  have : IsProbabilityMeasure μc := hμ
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (K * (r : ℝ) ^ (-3 : ℝ))) ?_).trans_eq ?_
  · filter_upwards [hell] with cf hcf using hfix cf hcf.1 hcf.2
  · rw [lintegral_const, measure_univ, mul_one]

end QD.Narrow
