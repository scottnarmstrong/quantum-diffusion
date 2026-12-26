module

public import QD.Proofs.RowsEvolution.Bracket
public import QD.Proofs.RowsEvolution.DriftData
public import QD.Proofs.RowsEvolution.Fourth
public import QD.Proofs.RowsEvolution.WardEvent
public import QD.Lib.DistWalkNorm
public import QD.Lib.ProfileBounds
public import QD.Lib.MomentKernel

/-!
# The data of Steps 2-3 at one parameter (proof of Lemma 18.5)

`local_data`: at an upper parameter `z` with `Re z ∈ [a₀, b₀]`, `0 < Im z ≤ 1`, a time `s_J ≤ s ≤ 1`, the upper solution `g₀` at
`s_J` with the crude bounds (`R = J^{ν₀}`), the branch `g` at `s`, the block change `≤ J^{-1/4}`, the distances of Proposition
11.1,
the invertibility and the tests: `StepTwoData` and `StepThreeData` for `G` and `G^*` with
`a = √(R²/δ)`, `g = δ⁻¹` (`δ = (9/10)R⁻¹h⁻²`, `ward_event`), `B = R h_d^{1/2}` (`fourth_bound`), the constants of (6.18) and
(18.5) (`bracket_data`, `rank_data`), and `w = C'R^{200}υh³`, `υ = B/h` (`drift_data`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_siteProj_mul_conjTranspose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteProj M x * Gᴴ‖ = ‖G * siteProj M x‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    siteProj_conjTranspose]

lemma norm_conjTranspose_mul_siteProj (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖Gᴴ * siteProj M x‖ = ‖siteProj M x * G‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    siteProj_conjTranspose]

lemma mem_pair_conjTranspose {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : G' ∈ ({Gᴴ, Gᴴᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ))) :
    G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
  rw [Matrix.conjTranspose_conjTranspose] at h
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The resolvent bounds at `s` from the crude bounds at `s_J` and the block change. -/
lemma resolvent_bounds {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₀ : Λ → ℂ} {R ε Cpr q J : ℝ} (hM : 0 < M)
    (hR : 2 ≤ R) (hε : ε ≤ (R ^ 2)⁻¹ / 10) (hCpr : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J)
    (hg : ∀ x, g x = siteTrace G x) (hg₀ : ∀ x, g₀ x = siteTrace G₀ x)
    (hlo : ∀ x, (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : ∀ x, (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef)
    (hoff : ∀ x y, matOpNorm (block G₀ x y) ≤ R * profile Cpr q J x.1 y.1)
    (hblk : ∀ x y, matOpNorm (block (G - G₀) x y) ≤ ε) :
    (∀ x, R⁻¹ ≤ (g₀ x).im) ∧ (∀ x, |(g x).im - (g₀ x).im| ≤ (R ^ 2)⁻¹ / 10) ∧
      (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) ∧
      (∀ x, matOpNorm (block G x x - block G₀ x x) ≤ (R ^ 2)⁻¹ / 10) := by
  have hR0 : 0 < R := by linarith
  have hR2 : (R ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hRinv : 2 * (R ^ 2)⁻¹ ≤ R⁻¹ := by
    rw [show (R ^ 2)⁻¹ = R⁻¹ * R⁻¹ by rw [sq, mul_inv]]
    have : R⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hR0 (by norm_num)]; linarith
    nlinarith [inv_pos.2 hR0]
  have hb : ∀ x, R⁻¹ ≤ (g₀ x).im ∧ (g₀ x).im ≤ R := fun x => by
    rw [hg₀]
    exact QD.Lib.SiteTraceImBounds.im_siteTrace_bounds hM G₀ x (hlo x) (hhi x)
  have hc : ∀ x, |(g x).im - (g₀ x).im| ≤ (R ^ 2)⁻¹ / 10 := fun x => by
    rw [hg, hg₀]
    refine (abs_im_siteTrace_sub_le G G₀ x).trans ?_
    rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact (hblk x x).trans hε
  refine ⟨fun x => (hb x).1, hc, fun x y => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 := hoff x y
    have h2 := mul_le_mul_of_nonneg_left (QD.Lib.ProfileBounds.profile_le_one hCpr hq hJ x.1 y.1) hR0.le
    have h3 := hblk x y
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h1 h3 ⊢
    have h4 : block G x y = block G₀ x y + block (G - G₀) x y := by
      rw [QD.Lib.M9RemovalBlocks.block_sub]; abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · have := abs_le.1 (hc x)
    have := hb x
    constructor <;> nlinarith
  · have h3 := hblk x x
    rw [QD.Lib.M9RemovalBlocks.block_sub] at h3
    exact h3.trans hε

/-- The numbers of `ward_event`: `δ⁻¹ ≤ R⁴h²`, `√(R²/δ) ≤ R⁴h/2` for `δ = (9/10)R⁻¹h⁻²`, `R ≥ 2`. -/
lemma ward_numbers {R h : ℝ} (hR2 : 2 ≤ R) (hh0 : 0 < h) :
    (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹ ≤ R ^ 4 * h ^ 2 ∧ √(R ^ 2 / (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)) ≤ R ^ 4 * h / 2 := by
  have hR0 : 0 < R := by linarith
  have hδ : (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹ = 10 / 9 * R * h ^ 2 := by field_simp
  have h5 : (32 : ℝ) ≤ R ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR2 5; norm_num at this; linarith
  have hR3 : 0 < R ^ 3 := pow_pos hR0 3
  have hh2 : 0 < h ^ 2 := pow_pos hh0 2
  constructor
  · rw [hδ]
    have h3 : (8 : ℝ) ≤ R ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR2 3; norm_num at this; linarith
    have : 10 / 9 * R ≤ R ^ 4 := by
      have e : R ^ 4 = R * R ^ 3 := by ring
      rw [e]; nlinarith
    exact mul_le_mul_of_nonneg_right this hh2.le
  · rw [Real.sqrt_le_left (by positivity), div_eq_mul_inv, hδ]
    have e1 : R ^ 2 * (10 / 9 * R * h ^ 2) = 10 / 9 * R ^ 3 * h ^ 2 := by ring
    have e2 : (R ^ 4 * h / 2) ^ 2 = R ^ 3 * R ^ 5 / 4 * h ^ 2 := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ hh2.le
    nlinarith

/-- **The data of Steps 2-3** at one parameter, for `G` and `G^*`. -/
theorem local_data (hBr : QD.M2Bracket.Stmt) (hRk : QD.RowsRankClaim.Stmt) (hDr : QD.M4DriftClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ} (ha : -2 < a₀) (hab : a₀ ≤ b₀) (hb : b₀ < 2) :
    ∃ Kb Kn C' L₀ ε₂₀ : ℝ, 0 ≤ Kb ∧ 0 ≤ Kn ∧ 0 < C' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε : ℝ, 0 < ε → ε ≤ ε₂₀ → ε ≤ 1 / 4 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ z : ℂ, z.re ∈ Set.Icc a₀ b₀ → 0 < z.im → z.im ≤ 1 →
    ∀ s : ℝ, 1 / 2 ≤ timeOf J → timeOf J ≤ s → s ≤ 1 →
    ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
      IsUpperSolution H₀ (walkMatrix c Λ) (timeOf J) z g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s z g →
    ∀ (Cpr q₀ sIn sFin : ℝ) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) (𝒬 : Matrix Λ Λ ℂ) (g₁ g₂ : Λ → ℂ),
      0 ≤ Cpr → 0 ≤ q₀ →
      let S := walkMatrix c Λ
      let G₀ := shiftedResolvent H₀ S (timeOf J) z g₀
      let G := shiftedResolvent H' S s z g
      let h := heightLength (1 - s) z.im
      let R := J ^ ν₀
      let hd := M3.familyLength Cd M3.baseLengthExp J h (heightLength (1 - timeOf J) z.im)
      let δ := 9 / 10 * R⁻¹ * (h ^ 2)⁻¹
      2 ≤ R → J ^ (-(1 / 4 : ℝ)) ≤ (R ^ 2)⁻¹ / 10 → 1024 / (4 - (max (-a₀) b₀) ^ 2) ≤ J →
      Real.log ((n : ℝ) + M) ≤ R → J / 2 ≤ h → R * √hd ≤ h →
      CrudeBoundsCore Cpr q₀ J R H₀ G₀ →
      (∀ x y, matOpNorm (block (G - G₀) x y) ≤ J ^ (-(1 / 4 : ℝ))) →
      distSame (1 - s) z.im (twoRes G G) (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ ε →
      distFromWalk S 𝒬 s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g₁ g₂ (twoRes G Gᴴ) < ENNReal.ofReal 3 →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) →
      M4.ContinuationTests 1 S g₀ G₀ G n J z.im s sIn sFin qStar Cd further →
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        StepTwoData S s G' (√(R ^ 2 / δ)) δ⁻¹ (R * √hd) Kb (Kb * (M : ℝ)⁻¹) (C' * R ^ 200 * (R * √hd / h) * h ^ 3) ∧
        StepThreeData S s G' (√(R ^ 2 / δ)) δ⁻¹ (R * √hd) (Kn / M) := by
  obtain ⟨Kb, hKb, hBD⟩ := bracket_data hBr
  obtain ⟨Kn, hKn, hRD⟩ := rank_data hRk
  obtain ⟨-, L₀, ε₂₀, -, hL₀, hε₀, C', hC', hDD⟩ := drift_data hDr hc0 hc1 ha hab hb
  refine ⟨Kb, Kn, C', L₀, ε₂₀, hKb.le, hKn.le, hC', hL₀, hε₀, ?_⟩
  intro ν₀ hν0 hν1 J hJ ε hε0 hεε hε4 n Λ hn hΛ c hc hdeg M hM z hz hzi hzi1 s hsJ hJs hs1 H₀ H' g₀ g hH₀ hH' hg₀ hg
    Cpr q₀ sIn sFin qStar Cd further 𝒬 g₁ g₂ hCpr hq₀ S G₀ G h R hd δ hR2 hJR hgapJ hlog hJh hυ hcrude hblk hdS hdW
    hunit hT
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hMpos : 0 < M := hM
  have hJ0 : 0 < J := by linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hpos : 0 < 1 - s + z.im := by linarith
  have hh0 : 0 < h := Real.rpow_pos_of_pos hpos _
  have hgU : IsUpperSolution H' S s z g := hg.resolve_right fun h0 => absurd h0.1 hzi.ne'
  obtain ⟨-, hdiag, hoff⟩ := hcrude
  obtain ⟨hg₀im, hclose, hblkR, hgim, hBBd⟩ := resolvent_bounds hMpos hR2 hJR hCpr hq₀ hJ0.le hgU.2.1.2 hg₀.2.1.2
    (fun x => (hdiag x).1) (fun x => (hdiag x).2) hoff hblk
  -- Ward
  have hcG : ∀ x, ‖block G x x‖ ≤ R ^ 2 := fun x => by
    rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm]; exact hblkR x x
  obtain ⟨hsite, hnorm⟩ := ward_event hc' hdeg hH' hs1 hzi hg hR1 hg₀im hclose hcG
  -- the gap
  set A := max (-a₀) b₀ with hAdef
  have hA : A < 2 := max_lt (by linarith) hb
  have hre : |z.re| ≤ A := abs_le.2 ⟨by have := le_max_left (-a₀) b₀; linarith [hz.1],
    hz.2.trans (le_max_right _ _)⟩
  have hgap := gap_bound hA hre hzi hzi1 hc' hdeg hgapJ hJs hs1 (hdS.trans hε4) hdW
  have hX4 := QD.Lib.DistWalkNorm.opNorm_twoRes_le (QD.Lib.Moment.norm_cplx_walkMatrix_le hc' hdeg) hA hre hzi hzi1
    hs0 hs1 le_rfl hdW
  have hXK := matOpNorm_sub_le_of_distSame (by linarith) hdS
  -- the fourth-power bound
  have hJpos : 0 < heightLength (1 - timeOf J) z.im := by
    refine Real.rpow_pos_of_pos ?_ _
    have : 1 - timeOf J = J ^ (-2 : ℝ) := by unfold timeOf; ring
    rw [this]; exact add_pos (Real.rpow_pos_of_pos hJ0 _) hzi
  have hdpos : 0 < hd := by
    refine mul_pos hh0 (lt_of_lt_of_le ?_ (le_max_right _ _))
    exact mul_pos (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_pos_of_pos (div_pos hJpos hh0) _)
  have h4 := fourth_bound rfl hT hR0 (fun x => (hdiag x).1) (fun x => (hdiag x).2) hdpos.le
  set υ := R * √hd / h with hυdef
  have hυ0 : 0 < υ := div_pos (mul_pos hR0 (Real.sqrt_pos.2 hdpos)) hh0
  have hυ1 : υ ≤ 1 := (div_le_one hh0).2 hυ
  have hυh : υ * h = R * √hd := by rw [hυdef]; field_simp
  have h4' : M3.FourthPowerHyp υ h G := fun G' hG' x₀ ψ hψ => by rw [hυh]; exact h4 G' hG' x₀ ψ hψ
  -- the norms for `drift_data`
  obtain ⟨hgR, haR⟩ := ward_numbers hR2 hh0
  have hnR : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ‖G'‖ ≤ R ^ 4 * h ^ 2 := by
    rintro G' (rfl | rfl)
    · exact hnorm.trans hgR
    · rw [Matrix.l2_opNorm_conjTranspose]; exact hnorm.trans hgR
  have hsR : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x,
      ‖siteProj M x * G'‖ + ‖G' * siteProj M x‖ ≤ R ^ 4 * h := by
    rintro G' (rfl | rfl) x
    · linarith [(hsite x).1, (hsite x).2]
    · rw [norm_siteProj_mul_conjTranspose, norm_conjTranspose_mul_siteProj]
      linarith [(hsite x).1, (hsite x).2]
  have hBB : M4.BasicBounds n J (M3.lengthR J ν₀) h G₀ G :=
    ⟨hlog, hJh, fun x => ⟨(hdiag x).1, (hdiag x).2, hBBd x⟩⟩
  have hdrift := hDD ν₀ hν0 hν1 J hJ ε hε0 hεε n Λ hΛ c hc hdeg M hM z hz hzi hzi1 (timeOf J) s hsJ hJs hs1 H₀ H' g₀ g
    hH₀ hH' (Or.inl hg₀) hg υ hυ0 hυ1 hBB hblkR hgim hX4 hXK hnR hsR h4'
  -- assemble
  have hunit' := isUnit_conjTranspose S s G hunit
  have hb₁ := hBD cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap.1
  have hb₂ := hBD cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s Gᴴ hs0 hs1 hunit' hgap.2
  have hr₁ := hRD cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap.1
  have hr₂ := hRD cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s Gᴴ hs0 hs1 hunit' hgap.2
  have hKr : 0 ≤ Kb * (M : ℝ)⁻¹ := mul_nonneg hKb.le (inv_nonneg.2 (Nat.cast_nonneg _))
  have hKn' : 0 ≤ Kn / M := div_nonneg hKn.le (Nat.cast_nonneg _)
  have hsite' : ∀ x, ‖Gᴴ * siteProj M x‖ ≤ √(R ^ 2 / δ) ∧ ‖siteProj M x * Gᴴ‖ ≤ √(R ^ 2 / δ) := fun x => by
    rw [norm_siteProj_mul_conjTranspose, norm_conjTranspose_mul_siteProj]
    exact ⟨(hsite x).2, (hsite x).1⟩
  have hnorm' : ‖Gᴴ‖ ≤ δ⁻¹ := by rw [Matrix.l2_opNorm_conjTranspose]; exact hnorm
  have h4'' : ∀ G'' ∈ ({Gᴴ, Gᴴᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ,
      M3.IsUnitVec ψ → √(∑ x, M3.columnWeight G'' x₀ ψ x ^ 2) ≤ R * √hd := fun G'' hG'' =>
    h4 G'' (mem_pair_conjTranspose hG'')
  rintro G' (rfl | rfl)
  · exact ⟨⟨hsite, hnorm, hb₁.1, hb₁.2.1, hb₁.2.2, h4, hunit, hdrift G (Or.inl rfl), hKb.le, hKr⟩,
      ⟨hsite, hnorm, h4, hr₁, hKn'⟩⟩
  · exact ⟨⟨hsite', hnorm', hb₂.1, hb₂.2.1, hb₂.2.2, h4'', hunit', hdrift _ (Or.inr rfl), hKb.le, hKr⟩,
      ⟨hsite', hnorm', h4'', hr₂, hKn'⟩⟩

end QD.RowsEvolution
