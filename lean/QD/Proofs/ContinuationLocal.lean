module

public import QD.Statements.M1.M1Sums
public import QD.Statements.M2.M2Ito
public import QD.Statements.M1.Stability
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Statements.M7.M7aInversesClaim
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Statements.M1.ResidualClaim
public import QD.Statements.M7.ContinuationLocal
public import QD.Proofs.ContinuationLocal.Inverses
public import QD.Proofs.ContinuationLocal.Instances
public import QD.Proofs.ContinuationLocal.Steps34
public import QD.Proofs.ContinuationLocal.Tail

/-!
# Lemma 11.3: localization on a doubling interval

 .
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator
open QD.Lib.FContinuationShared (heightLength_sq_inv)

namespace QD.ContinuationLocal

theorem proof : QD.M1Sums.Stmt → QD.M2Ito.Stmt → QD.Stability.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.M7aInversesClaim.Stmt → QD.ExistResidualDrift.Stmt → QD.ResidualClaim.Stmt → QD.ContinuationLocal.Stmt := by
  intro hSums _ hStab hExp hInv _ hRes cstar hc0 hc12 a b ha hab hb Cgrid hCgrid qStar hq Cd hCd further hfurther ν₀ hν0 hν
  obtain ⟨cI, CI, εI, τI, hcI, hCI, hεI, hτI, hI⟩ := hInv cstar hc0 hc12 a b ha hab hb
  obtain ⟨cE, hcE, hblkE⟩ := block_le_exp hExp
  have hq14 : 10 ^ 14 ≤ qStar := by
    have h1 : ((10 ^ 14 : ℕ) : ℝ) < qStar := by
      rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 by norm_num] at hq
      push_cast
      linarith
    exact_mod_cast h1.le
  refine ⟨min εI 1, lt_min hεI one_pos, ?_⟩
  intro ε₂ hε0 hε N
  have hεI' : ε₂ ≤ εI := hε.trans (min_le_left _ _)
  have hε1 : ε₂ ≤ 1 := hε.trans (min_le_right _ _)
  obtain ⟨Hl, hHl8, hHl⟩ := localize (C₀ := 2 * CI + 5) (A₀ := cI⁻¹) (Cd := Cd) hcE (by linarith) hCgrid qStar hq14 N
  refine ⟨max (2 * Hl) (τI⁻¹ + 1), ?_⟩
  intro M J hJ n hsetup Λ _ hcube cf hcf hdeg 𝒢 hgrid η z₁ z₂ hη0 hz1 hz2 hre1 hre2 hηJ hηeq S 𝒬 R sJ sF hgt msc mscLow
    k sa sb s s' hsJa hbF hka hkb hsa hss' hs'b H₀ H g₀₁ g₀₂ g₁ g₂ hH₀ hH hr₀ hr G₀ Gs Stop hStop₁ hStop₂ hdist hsame
    hreal G₁ G₂ X Δ vs h₀ ZeroSums Local
  -- numerical facts
  obtain ⟨hJ2, -, -, hn90, hMR⟩ := hsetup
  have hJp : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1 (by norm_num)) hn90
  have hn0 : (0 : ℝ) < n := by linarith
  have hJm : J ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hJp.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hsJ0 : 0 ≤ sJ := by
    change 0 ≤ 1 - J ^ (-2 : ℝ)
    linarith
  have hnm : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hsF1 : sF ≤ 1 := by
    change M7.finalTime n η ≤ 1
    unfold M7.finalTime
    split_ifs
    · linarith
    · exact le_rfl
  have hs'1 : s' ≤ 1 := hs'b.trans (hbF.trans hsF1)
  have hpos' : ∀ t, t ≤ s' → 0 < 1 - t + η := by
    intro t ht
    rcases eq_or_lt_of_le hη0 with h0 | h0
    · have : sF = 1 - (n : ℝ) ^ (-2 : ℝ) := by
        change M7.finalTime n η = _
        unfold M7.finalTime
        rw [ite_eq_left h0.symm]
      have : s' < 1 := by linarith
      linarith
    · linarith
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJp _
  -- monotonicity of the length
  have hgt_mono : ∀ t t', t ≤ t' → t' ≤ s' → hgt t ≤ hgt t' := by
    intro t t' htt ht'
    change (1 - t + η) ^ (-(1 / 2 : ℝ)) ≤ (1 - t' + η) ^ (-(1 / 2 : ℝ))
    exact Real.rpow_le_rpow_of_nonpos (hpos' t' ht') (by linarith) (by norm_num)
  have hgt2 : hgt s' ≤ 2 * hgt sa := by
    have h1 : hgt s' ≤ hgt sb := by
      change (1 - s' + η) ^ (-(1 / 2 : ℝ)) ≤ (1 - sb + η) ^ (-(1 / 2 : ℝ))
      rcases eq_or_lt_of_le hη0 with h0 | h0
      · have : sF = 1 - (n : ℝ) ^ (-2 : ℝ) := by
          change M7.finalTime n η = _
          unfold M7.finalTime
          rw [ite_eq_left h0.symm]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [hkb] at h1
    exact h1.trans (min_le_left _ _)
  -- the orbital number is positive
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    swap
    · exact h0
    obtain ⟨x⟩ := ‹Nonempty Λ›
    have hg : g₁ x = siteTrace (Gs z₁ g₁) x := by
      rcases hStop₁.2.1 with h1 | ⟨h1, h2⟩
      · exact h1.2.1.2 x
      · have e : (z₁.re : ℂ) = z₁ := Complex.ext rfl (by simp [h1])
        have := h2.2.1.2 x
        rwa [e] at this
    have : g₁ x = 0 := by
      subst h0
      rw [hg]
      simp [siteTrace]
    have h3 := (hStop₁.2.2.2.2.1.2.1 x).1
    rw [this, Complex.zero_im] at h3
    exact absurd h3 (not_le.2 (inv_pos.2 (pow_pos hR0 2)))
  have hbox : IsBox Λ := by
    obtain ⟨a₀, rfl⟩ := hcube
    refine ⟨_, _, fun i => ?_, rfl⟩
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    simp only
    linarith
  -- Step 2: the inverses
  have hXclose : (hgt s ^ 2)⁻¹ * matOpNorm (X - walkKernel S s (msc z₁) (conj (msc z₂))) ≤ ε₂ := by
    have h1 := distOpp_second_le hε0.le hdist
    have em : mscLow z₂ = conj (msc z₂) := mscLow_eq z₂
    rw [em] at h1
    have h2 := le_norm_specGap hz1 hz2 hη0
    have e : (hgt s ^ 2)⁻¹ = 1 - s + η := heightLength_sq_inv (hpos' s hss')
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) h1
  have hjac : ∀ (z : ℂ) (g : Λ → ℂ), M4.IsStabilityBranch H S s z g →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z g) (Gs z g) * cplx S)) := by
    intro z g hbr
    rcases hbr with h1 | ⟨h1, h2⟩
    · exact ((hStab cstar hc0 hc12 Λ hbox cf hcf hdeg M hM H hH s (hsJ0.trans hsJa |>.trans hsa) (hss'.trans hs'1)).2.1
        z g h1).2.2
    · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h1])
      have := h2.2.2.2
      rwa [e] at this
  obtain ⟨hfI, hIs⟩ := hI ε₂ hε0 hεI' n Λ hcube cf hcf hdeg η z₁ z₂ hη0 hη1 hz1 hz2 hre1 hre2
  obtain ⟨hIa, -, hKp, -, -, hIc, -, hId⟩ :=
    hIs sa s s' (hsJ0.trans hsJa) hsa hss' hs'1 (by have := hpos' s' le_rfl; linarith) hgt2
  have hcls : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) ∧ IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X)) ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z₁ g₁) (Gs z₁ g₁) * cplx S)) ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z₂ g₂) (Gs z₂ g₂) * cplx S)) ∧
      0 < ‖Δ‖ + (1 - s') ∧
      (η = 0 → IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) X * (1 - cplx S)))) := by
    obtain ⟨u1, u2, -, -⟩ := hIc X (Or.inl hXclose)
    refine ⟨u1, u2, hjac z₁ g₁ hStop₁.2.1, hjac z₂ g₂ hStop₂.2.1, ?_, fun h0 => ?_⟩
    · have := le_norm_specGap hz1 hz2 hη0
      have := hpos' s' le_rfl
      change 0 < ‖specGap z₁ (conj z₂)‖ + (1 - s')
      linarith
    · exact (hId h0 (hηeq h0) X hXclose).2.2.1
  -- Step 1: the zero sums
  have hsolve : ∀ (z : ℂ) (g : Λ → ℂ), M4.IsStabilityBranch H S s z g → SolvesShifted H S s z g := by
    intro z g hbr
    rcases hbr with h1 | ⟨h1, h2⟩
    · exact h1.2.1
    · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h1])
      have := h2.2.1
      rwa [e] at this
  have hs0 : 0 ≤ s' := hsJ0.trans (hsJa.trans (hsa.trans hss'))
  obtain ⟨hA₁, hg₁⟩ := hsolve z₁ g₁ hStop₁.2.1
  obtain ⟨hA₂, hg₂⟩ := hsolve z₂ g₂ hStop₂.2.1
  obtain ⟨hZn, hZd⟩ := zeroSums_centred hRes hSums hc0 hc12 ha hab hb hbox cf hcf hdeg 𝒢 hM s s' hs0 hs'1 η hη0 hη1
    z₁ z₂ hz1 hz2 hre1 hre2 hcls.2.2.2.2.1 H hH g₁ g₂ hA₁ hg₁ hcls.2.2.1 hA₂ hg₂ hcls.2.2.2.1 hcls.1
  have hZc : η = 0 → (∀ ι : CubeDirection Λ M, ZeroSums (M7.comparisonNoise S 𝒬 0 vs s s' G₁ G₂ ι)) ∧
      ∀ r : Root Λ, ZeroSums (M7.comparisonRootDrift S 𝒬 0 vs s s' G₁ G₂ r) := by
    intro h0
    have hz : z₁ = z₂ := hηeq h0
    have hτ : 1 - s' ≠ 0 := by
      have := hpos' s' le_rfl
      rw [h0] at this
      linarith
    have hc : conj z₂ = z₂ := Complex.ext rfl (by rw [Complex.conj_im, hz2, h0, neg_zero])
    have hΔ : specGap z₁ (conj z₂) = 0 := by rw [hc, hz, specGap, sub_self, zero_div]
    have hvs : vs ≠ 0 := by
      have hm1 : msc z₁ = mscBoundary z₁.re := by simp only [msc, hz1, h0, lt_irrefl, ite_false]
      have hm2 : mscLow z₂ = conj (mscBoundary z₂.re) := by simp only [mscLow, hz2, h0, lt_irrefl, ite_false]
      have hE : z₁.re ∈ Set.Ioo (-2 : ℝ) 2 := ⟨ha.trans_le hre1.1, hre1.2.trans_lt hb⟩
      change vStarPair (msc z₁) (mscLow z₂) ≠ 0
      rw [hm1, hm2, ← hz, vStarPair]
      intro h
      have him : (mscBoundary z₁.re - conj (mscBoundary z₁.re)).im = 0 := by
        rw [div_eq_zero_iff] at h
        rcases h with h | h
        · rw [h, Complex.zero_im]
        · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have hpos4 : 0 < 4 - z₁.re ^ 2 := by
        rw [show 4 - z₁.re ^ 2 = (2 - z₁.re) * (z₁.re + 2) by ring]
        exact mul_pos (by linarith only [hE.2]) (by linarith only [hE.1])
      have hsq : 0 < Real.sqrt (4 - z₁.re ^ 2) := Real.sqrt_pos.2 hpos4
      simp only [mscBoundary, Complex.sub_im, Complex.conj_im, Complex.add_im, Complex.neg_im, Complex.div_ofNat_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.div_ofNat_re]
        at him
      linarith
    exact zeroSums_comparison hRes hc0 hc12 hbox cf hcf hdeg 𝒢 hM s s' hτ z₁ z₂ hΔ vs hvs H hH g₁ g₂ hA₁ hg₁
      hcls.2.2.1 hA₂ hg₂ hcls.2.2.2.1 hcls.1 (hcls.2.2.2.2.2 h0)
  refine ⟨hcls, hZn, hZd, hZc, ?_⟩
  -- Steps 3-4: the scales
  have hηJ2 : η ≤ J ^ (-2 : ℝ) := hηJ.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have hsJ1 : 1 - sJ = J ^ (-2 : ℝ) := by
    change 1 - timeOf J = _
    unfold timeOf
    ring
  have hsa' : sa ≤ s' := hsa.trans hss'
  have hh₀J : J / 2 ≤ h₀ := by
    have h1 := half_le_heightLength hJ1 hη0 hηJ2
    have h2 : hgt sJ ≤ hgt sa := hgt_mono sJ sa hsJa hsa'
    have e : hgt sJ = heightLength (J ^ (-2 : ℝ)) η := by
      change heightLength (1 - sJ) η = _
      rw [hsJ1]
    change J / 2 ≤ hgt sa
    rw [e] at h2
    exact h1.trans h2
  have hhs : hgt s ≤ 2 * h₀ := (hgt_mono s s' hss' le_rfl).trans hgt2
  have hh₀s : h₀ ≤ hgt s := hgt_mono sa s hsa hss'
  have hhn : hgt s ≤ n := hStop₁.2.2.2.2.1.2.2.2.2.1
  obtain ⟨hHx, hJx, hR1, hRx, hR10, hMx, hlog, hτs⟩ := scale_facts (s := s) ((le_max_left _ _).trans hJ) hHl8
    ((le_max_right _ _).trans hJ) hτI hν0 hν hMR hh₀J (hsJa.trans hsa) hsJ1
  have hh1 : 1 ≤ hgt s := le_trans (by linarith only [hh₀J, hJ2]) hh₀s
  have hhpos : 0 < hgt s := lt_of_lt_of_le one_pos hh1
  -- the walk and the cells
  obtain ⟨hWOK, hSsym, hSrow, hSnn⟩ := walk_facts (Λ := Λ) (fun x j => hc0.le.trans (hcf x j)) hdeg
  have hSn : ‖cplx S‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic (walkMatrix cf Λ) (fun x y => QD.Lib.Walk.walkMatrix_symm x y)
      hSnn hSrow
  obtain ⟨hQs, hQr, hQn⟩ := cell_facts 𝒢
  have hwQ : (M3.gridDiameter 𝒢 : ℝ) ≤ 2 * Cgrid * h₀ := by
    have := mul_le_mul_of_nonneg_left hJx hCgrid.le
    linarith only [this, hgrid]
  -- the times
  have hs00 : 0 ≤ s := hsJ0.trans (hsJa.trans hsa)
  have hs1' : 0 ≤ 1 - s := by linarith only [hss', hs'1]
  have hτ'0 : 0 ≤ 1 - s' := by linarith only [hs'1]
  have hps := hpos' s hss'
  have e2 : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
    rw [← heightLength_sq_inv hps, inv_inv]
  have hτh : (1 - s) * hgt s ^ 2 ≤ 1 := by
    change (1 - s) * heightLength (1 - s) η ^ 2 ≤ 1
    rw [e2, ← div_eq_mul_inv, div_le_one hps]
    linarith only [hη0]
  have hτc : (s' - s) * hgt s ^ 2 ≤ 3 / 4 := by
    change (s' - s) * heightLength (1 - s) η ^ 2 ≤ 3 / 4
    rw [e2, ← div_eq_mul_inv, div_le_iff₀ hps]
    linarith only [hIa]
  -- Step 3: the resolvents at both scales
  have hr₁ := res_facts hblkE hH hr hSnn hSrow (hsolve z₁ g₁ hStop₁.2.1).1 hR1 hRx hz1 hη0 hs1' hps
    (fun x => (hStop₁.2.2.2.2.1.2.1 x).1) hStop₁.2.2.1 hhs
  have hr₂ := res_facts hblkE hH hr hSnn hSrow (hsolve z₂ g₂ hStop₂.2.1).1 hR1 hRx hz2 hη0 hs1' hps
    (fun x => (hStop₂.2.2.2.2.1.2.1 x).1) hStop₂.2.2.1 hhs
  have hG₂n : ‖G₂‖ ≤ 4 * h₀ ^ 4 := by
    change ‖(Gs z₂ g₂)ᴴ‖ ≤ _
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hr₂.1
  have hnear := near_exists hStop₁.2.2.2.2.2 hStop₂.2.2.2.2.2 hCd hJ1 hJx hh1 hhs (hgt_mono sJ s (hsJa.trans hsa) hss')
    (Real.rpow_nonneg (le_of_lt (hpos' sJ (hsJa.trans hsa'))) _)
  have hfar : ∃ b₂ : ℝ, 0 < b₂ ∧ b₂ ≤ 4 * R ^ 2 * h₀ ^ 2 ∧
      ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂) → ∀ y z : Λ,
        ‖block G' y z‖ ≤ 2 * b₂ * Real.exp (-(cE * supDist y.1 z.1) / (1 + R ^ 2 * b₂)) :=
    ⟨_, hr₁.2.1, hr₁.2.2.1, by
      rintro G' (rfl | rfl) y z
      · exact hr₁.2.2.2 _ (Or.inl rfl) y z
      · exact hr₂.2.2.2 _ (Or.inr rfl) y z⟩
  -- Step 2: the sizes of the inverted matrices
  have hJacB : ∀ (z : ℂ) (g₀ g : Λ → ℂ), z.im = η → z.re ∈ Set.Icc a b → Stop z g₀ g →
      InvBound (2 * CI + 5) (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z g) (Gs z g) * cplx S)) := by
    intro z g₀ g hz hre hSt
    obtain ⟨-, hIz⟩ := hI ε₂ hε0 hεI' n Λ hcube cf hcf hdeg η z z hη0 hη1 hz hz hre hre
    obtain ⟨-, -, -, -, hKpp, -, hJe, -⟩ :=
      hIz sa s s' (hsJ0.trans hsJa) hsa hss' hs'1 (hpos' s' le_rfl) hgt2
    exact jac_bound hSn hKpp hSt.2.2.2.2.1.2.2.2.1 hhpos hε1 hs1' (by linarith only [hs00]) hτh hCI.le (hJe hτs _)
  have hI₂ : InvBound (2 * CI + 5) (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)) := by
    have := invBound_conj (hJacB z₂ g₀₂ g₂ hz2 hre2 hStop₂)
    rwa [map_conj_oneSub, ← twoRes_conjTranspose] at this
  obtain ⟨u1, u2, i1, i2⟩ := hIc X (Or.inl hXclose)
  obtain ⟨n1, n2⟩ := norm_cont_le hSn hKp hhpos hXclose hε1 (by linarith only [hss']) hτc
  have hA2 : ‖1 - cplx S‖ ≤ 2 := by
    have := QD.Lib.Approx.norm_one_le (n := Λ)
    linarith only [norm_sub_le (1 : Matrix Λ Λ ℂ) (cplx S), this, hSn]
  have hF : η = 0 → InvBound (2 * CI + 5)
      (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S))) := by
    intro h0
    obtain ⟨hY, hK, hu, -, hinv, -⟩ := hId h0 (hηeq h0) X hXclose
    exact ⟨hu, (norm_transfer_le hA2 hτ'0 hY hK (by linarith only [hs0]) hε1 hCI.le).trans (by linarith only [hCI]),
      hinv.trans (by linarith only [hCI])⟩
  -- the multipliers
  have em : mscLow z₂ = conj (msc z₂) := mscLow_eq z₂
  have hmsc : ∀ z : ℂ, z.re ∈ Set.Icc a b → ‖msc z‖ ≤ 1 := fun z hre =>
    norm_msc_le (by linarith only [hre.1, ha]) (by linarith only [hre.2, hb])
  have hvs : ‖vs‖ ≤ 1 := by
    refine norm_vStarPair_le (hmsc z₁ hre1) ?_
    rw [em, Complex.norm_conj]
    exact hmsc z₂ hre2
  have hvs' : vs = vStarPair (msc z₁) (conj (msc z₂)) := by
    change vStarPair (msc z₁) (mscLow z₂) = _
    rw [em]
  have hmult := norm_mult_le hcI hτ'0 hcls.2.2.2.2.1 (v := vs) (by rw [hvs']; exact hfI (1 - s') hτ'0)
  have hΔ0 : η = 0 → Δ = 0 := by
    intro h0
    have hc : conj z₂ = z₂ := Complex.ext rfl (by rw [Complex.conj_im, hz2, h0, neg_zero])
    change specGap z₁ (conj z₂) = 0
    rw [hc, hηeq h0, specGap, sub_self, zero_div]
  -- Step 4
  obtain ⟨gN, gF⟩ := hHl Λ M n S 𝒬 (M3.gridDiameter 𝒢 : ℝ) s s' h₀ R G₁ G₂ Δ vs (η = 0) hHx hcube
    (hh₀s.trans hhn) hM hMx hR1 hRx hR10 hlog hWOK hSsym hQs hQr hQn (Nat.cast_nonneg _) hwQ hs1'
    (by linarith only [hs00]) (by linarith only [hss']) (by linarith only [hs00, hs'1]) hτ'0
    (by linarith only [hs00, hss']) hr₁.1 hG₂n hnear hfar (hJacB z₁ g₀₁ g₁ hz1 hre1 hStop₁) hI₂
    ⟨u1, n1.trans (by linarith only [hCI]), i1.trans (by linarith only [hCI])⟩
    ⟨u2, n2.trans (by linarith only [hCI]), i2.trans (by linarith only [hCI])⟩ hvs hmult.1 hmult.2 hΔ0 hF
  refine ⟨fun ι => ⟨fun x y => ⟨((gN ι.root).1 ι rfl).1 x y, ((gF ι.root).1 ι rfl).1 x y⟩,
    fun x y => ⟨((gN ι.root).1 ι rfl).2.1 x y, ((gF ι.root).1 ι rfl).2.1 x y⟩,
    fun h0 x y => ⟨((gN ι.root).1 ι rfl).2.2 h0 x y, ((gF ι.root).1 ι rfl).2.2 h0 x y⟩⟩,
    fun r => ⟨fun x y => ⟨(gN r).2.1 x y, (gF r).2.1 x y⟩, fun x y => ⟨(gN r).2.2.1 x y, (gF r).2.2.1 x y⟩,
    fun h0 x y => ⟨(gN r).2.2.2 h0 x y, (gF r).2.2.2 h0 x y⟩⟩⟩

end QD.ContinuationLocal
