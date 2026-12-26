module

public import QD.Proofs.DMIdentifyClaim.Cut
public import QD.Proofs.DMIdentifyClaim.Asymp
public import QD.Statements.M10.PCut
public import QD.Lib.AnnealedTransfer
public import QD.Lib.GoodAe
public import QD.Lib.PersistShared
public import QD.Lib.M6Path
public import QD.Lib.DMIdentifyShared

/-!
# `DMIdentifyClaim`: from the cube pairing on the Brownian realization to the infinite-volume pairing for every model of (H)

proof of Proposition 17.2 ("replacing both resolvents in the first line of (17.4) by the infinite-volume ones
gives an error tending to zero in probability, as in Step 2"). Fix `r ≥ 1` with `Kr + 1 ≤ r⁴/4`, the cube `Λ` of side `n = ⌈r⁴⌉`
centred near `0` and `z = E + ir^{-2}`. On the product space `Cond × Ω₁`, suppose that outside a set of measure `≤ a` the cube
pairing `r^{-5}∑ f₂(x/r) X_1(z, z̄)_{xy} f₁(y/r)` is within `ε - err(r)` of `L`. For every field `c` with (C3), (15.1) of
Proposition 15.1
(`D = 1`) holds outside an event of probability `≤ n^{-1}`, the matrix is good almost surely, and there the infinite-volume
pairing (a measurable function `pairingOf` of the matrix) is within `err(r)` of the cube pairing (`norm_pairingOf_sub_le`,
`cut_bound_le`). `QD.Lib.AnnealedTransfer.measure_not_mem_le` transfers the bound to every probability space carrying `(c, H)`
with (H), where the matrix is almost surely good (`QD.Lib.GoodAe`) and `pairingOf` is the pairing of the given calculus.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate Matrix

namespace QD.DMIdentifyClaim

open QD.Lib.ResolventLimit QD.Lib.DMIdentifyShared

/-- The error bound `64 K M² K (2 r^{21} δ + r^{19} δ²)` with `δ = A r^{21} e^{-c₀ r}`. -/
noncomputable def errBound (K A c₀ : ℝ) (M : ℕ) (r : ℝ) : ℝ :=
  64 * K * (M : ℝ) ^ 2 * K * (2 * (r ^ 21 * (A * r ^ 21 * Real.exp (-(c₀ * r)))) +
    r ^ 19 * (A * r ^ 21 * Real.exp (-(c₀ * r))) * (A * r ^ 21 * Real.exp (-(c₀ * r))))

lemma tendsto_errBound (K A : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (M : ℕ) : Tendsto (errBound K A c₀ M) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => r ^ 21 * (A * r ^ 21 * Real.exp (-(c₀ * r)))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_mul 42 hc₀).const_mul A
    rw [mul_zero] at this
    exact this.congr fun r => by ring
  have h2 : Tendsto (fun r : ℝ => r ^ 19 * (A * r ^ 21 * Real.exp (-(c₀ * r)))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_mul 40 hc₀).const_mul A
    rw [mul_zero] at this
    exact this.congr fun r => by ring
  have h3 : Tendsto (fun r : ℝ => A * r ^ 21 * Real.exp (-(c₀ * r))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_mul 21 hc₀).const_mul A
    rw [mul_zero] at this
    exact this.congr fun r => by ring
  have := ((h1.const_mul 2).add (h2.mul h3)).const_mul (64 * K * (M : ℝ) ^ 2 * K)
  simp only [mul_zero, add_zero] at this
  exact this

/-- **The transfer**: for every probability space carrying `(c, H)` with (H) and a calculus, the infinite-volume pairing at
`z = E + ir^{-2}` is within `ε` of `L` outside an event of probability `≤ a + r^{-1}`. -/
theorem transfer_bound (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {μ : Measure Cond}
    [IsProbabilityMeasure μ] (hell : IsElliptic cstar μ) {M : ℕ} (hM : 1 ≤ M)
    {Ω₁ : Type} [mΩ₁ : MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ} (hW₁ : IsBrownianFamily P₁ ℱ₁ W₁)
    {K : ℝ} (hK : 0 ≤ K) {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₁ : IsTestFunctionWithin K f₁)
    (hf₂ : IsTestFunctionWithin K f₂) :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ r : ℝ, 1 ≤ r → K * r + 1 ≤ r ^ 4 / 4 → ∀ (E : ℝ) (L : ℂ) (ε : ℝ)
      (Rset : Set (Cond × Ω₁)) (a : ℝ≥0∞), (μ.prod P₁) Rset ≤ a →
      (∀ q : Cond × Ω₁, q ∉ Rset →
        ‖testPairing r f₂ (twoRes
          (hermitianBM (walkMatrix q.1 (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊)) W₁ 1 q.2 -
            ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) •
              (1 : Matrix (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊ × Fin M) (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊ × Fin M) ℂ))⁻¹
          (hermitianBM (walkMatrix q.1 (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊)) W₁ 1 q.2 -
            conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) •
              (1 : Matrix (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊ × Fin M) (cube (corner ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊ × Fin M) ℂ))⁻¹)
          f₁ - L‖ + err r < ε) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
        IsConditionalHamiltonian M P c H → P.map c = μ →
        ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ ω ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H ω)).closure (Φ ω)) →
          P {w | ε ≤ dist (hsKernelPairing (Φ w) ((E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I) r f₁ f₂) L} ≤
            a + ENNReal.ofReal (r ^ (-1 : ℝ)) := by
  have hPC' := hPC
  obtain ⟨C, c, hC, hc, CD, hcut⟩ := hPC
  set B₀ := |CD 1| + 1 with hB₀
  have hB₀0 : 0 < B₀ := by positivity
  set c₀ := c / (24 * B₀) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set A := 96 * C * B₀ with hA
  refine ⟨errBound K A c₀ M, tendsto_errBound K A hc₀0 M, ?_⟩
  intro r hr1 hrK E L ε Rset a hRa hresp Ω _ P cH H hHc hmap Φ hΦ
  set n := ⌈r ^ 4⌉₊ with hn
  set Λ := cube (corner n) n with hΛ
  set η : ℝ := (r ^ 2)⁻¹ with hη
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I with hz
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hzeq : (E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I = z := by
    rw [hz, hη, Complex.ofReal_inv]
  have hzim : z.im = η := by simp [hz]
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr1)
  have hzpos : 0 < z.im := hzim ▸ hη0
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hr1
  have hn1 : r ^ 4 ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * r ^ 4 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r ^ 4)
    linarith
  have hn1' : 1 ≤ n := by exact_mod_cast hr4.trans hn1
  set m := n / 2 with hm
  have hm' : ((n : ℝ) - 1) / 2 ≤ (m : ℝ) := by
    have h2 : n ≤ 2 * m + 1 := by omega
    have : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast h2
    linarith
  set Rd : ℝ := (m : ℝ) - K * r with hRd
  have hRd4 : r ^ 4 / 4 ≤ Rd := by rw [hRd]; linarith
  have hRd0 : 0 ≤ Rd := le_trans (by positivity) hRd4
  -- the supports of the rescaled tests lie in the cube
  have hcoord : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℂ}, IsTestFunctionWithin K f → ∀ x : Site,
      sampleScaled r f x ≠ 0 → ∀ i, |(x i : ℝ)| ≤ K * r :=
    fun hf x hx i => abs_coord_le_of_sample_ne_zero hr0 hf.2.1 hx i
  have hmemΛ : ∀ x : Site, (∀ i, |(x i : ℝ)| ≤ K * r) → x ∈ Λ := by
    intro x hx
    refine mem_cube_corner fun i => ?_
    have h1 : |(x i : ℝ)| < (m : ℝ) := by linarith [hx i]
    have h2 : ((|x i| : ℤ) : ℝ) < (((m : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_natCast]
      exact h1
    exact_mod_cast h2
  have hzero : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℂ}, IsTestFunctionWithin K f → ∀ x : Site, x ∉ Λ →
      sampleScaled r f x = 0 := fun hf x hx => by
    by_contra k
    exact hx (hmemΛ x (hcoord hf x k))
  have hbound : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℂ}, IsTestFunctionWithin K f → ∀ x : Site,
      ‖sampleScaled r f x‖ ≤ K := fun hf x => by
    have := hf.2.2 0 (Nat.zero_le _) (r⁻¹ • Site.toE x)
    rwa [norm_iteratedFDeriv_zero] at this
  -- the cut bound
  set δb : ℝ := A * r ^ 21 * Real.exp (-(c₀ * r)) with hδb
  have hδb0 : 0 ≤ δb := by positivity
  have hfield : ∀ cf : Cond, ∃ S : Set Ω₁,
      ((∀ x j, cstar ≤ cf x j) ∧ (∀ x, cf.degree x ≤ 1 / 2) → P₁ S ≤ ENNReal.ofReal ((n : ℝ) ^ (-1 : ℝ))) ∧
      ∀ ω, ω ∉ S → QD.Lib.ResolventLimit.Good (latticeBM cf W₁ 1 ω) ∧
        ∀ Φ₀ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
          UnboundedSpectral.IsBorelCalculus (hamOp (latticeBM cf W₁ 1 ω)).closure Φ₀ →
          ∀ y : Λ, sampleScaled r f₁ y.1 ≠ 0 → ∀ o' : Fin M,
            ‖Φ₀ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o') -
              extendCubeVec ((hermitianBM (walkMatrix cf Λ) W₁ 1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
                restrictToCube Λ (basisVec y.1 o'))‖ ≤ δb := by
    intro cf
    by_cases hcf : (∀ x j, cstar ≤ cf x j) ∧ (∀ x, cf.degree x ≤ 1 / 2)
    swap
    · exact ⟨Set.univ, fun h => absurd h hcf, fun ω hω => absurd (Set.mem_univ ω) hω⟩
    obtain ⟨-, has, hcutting⟩ := hcut cstar hc0 hc1 cf hcf.1 hcf.2 M hM Ω₁ mΩ₁ P₁ ℱ₁ W₁ hW₁
    have hev := hcutting 1 one_pos n Λ hn1' ⟨corner n, rfl⟩
    obtain ⟨S₁, hS₁, hQ⟩ := exists_set_of_measure_le hev
    have hnull : P₁ {ω | ¬ QD.Lib.ResolventLimit.Good (latticeBM cf W₁ 1 ω)} = 0 := by
      have has' := ae_iff.1 has
      refine measure_mono_null ?_ has'
      intro ω hω k
      exact hω <| good_of_growth (QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W₁ 1 ω)
        (fun a b hab => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W₁ 1 ω hab) k.2
    refine ⟨S₁ ∪ {ω | ¬ QD.Lib.ResolventLimit.Good (latticeBM cf W₁ 1 ω)}, fun _ => ?_, fun ω hω => ?_⟩
    · refine (measure_union_le _ _).trans ?_
      rw [hnull, add_zero]
      exact hS₁
    · rw [Set.mem_union, not_or] at hω
      obtain ⟨-, -, hcl⟩ := hQ ω hω.1
      refine ⟨not_not.1 hω.2, fun Φ₀ hΦ₀ y hy o' => ?_⟩
      have hsupp : ∀ p : Site × Fin M, (basisVec y.1 o' : Site × Fin M → ℂ) p ≠ 0 →
          p.1 ∈ Λ ∧ ∀ y' : Site, y' ∉ Λ → Rd ≤ (supDist p.1 y' : ℝ) := by
        intro p hp
        have hpe : p = (y.1, o') := by
          by_contra k
          exact hp (by simp [basisVec, lp.single_apply, k])
        subst hpe
        exact ⟨y.2, fun y' hy' => le_supDist_of_notMem (hcoord hf₁ y.1 hy) hy'⟩
      have h := (hcl Φ₀ hΦ₀ E η Rd hη0 hη1 hRd0 (basisVec y.1 o') hsupp).1
      refine h.trans ?_
      rw [basisVec, lp.norm_single (by norm_num), norm_one, mul_one]
      exact cut_bound_le hC hc hM hr1 hRd4
  choose bad hbad hbadgood using hfield
  -- the set of good matrices
  set T : Set (Mat M) := {h | QD.Lib.ResolventLimit.Good h ∧ dist (pairingOf Λ z r f₁ f₂ h) L < ε} with hT
  have hTm : MeasurableSet T :=
    measurableSet_good.inter (measurableSet_lt ((measurable_pairingOf Λ hzpos.ne' r f₁ f₂).dist measurable_const)
      measurable_const)
  have hgood : ∀ cf ω, (cf, ω) ∉ Rset → ω ∉ bad cf → latticeBM cf W₁ 1 ω ∈ T := by
    intro cf ω hq hb
    obtain ⟨g, hcons⟩ := hbadgood cf ω hb
    obtain ⟨Φ₀, hΦ₀⟩ := g.exists_calculus
    refine ⟨g, ?_⟩
    have hY := hresp (cf, ω) hq
    have hd := norm_pairingOf_sub_le (H1 := hermitianBM (walkMatrix cf Λ) W₁ 1 ω)
      (QD.Lib.M6Path.isHermitian_input _ _) g hΦ₀ hzpos hM hr0 (hbound hf₁) (hbound hf₂) hδb0
      (fun y hy o' => hcons Φ₀ hΦ₀ y hy o')
    have hcard : (Λ.card : ℝ) = (n : ℝ) ^ 3 := by
      rw [QD.Lib.PersistShared.card_cube ⟨corner n, rfl⟩]
      push_cast
      rfl
    have herr : (r ^ 5)⁻¹ * ((Λ.card : ℝ) ^ 2 * (K * ((M : ℝ) ^ 2 * (δb * (2 * z.im⁻¹ + δb))) * K)) ≤
        errBound K A c₀ M r := by
      rw [hcard, hzim, hη, inv_inv]
      have hn3 : ((n : ℝ) ^ 3) ^ 2 ≤ ((2 * r ^ 4) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hn2 3) 2
      calc (r ^ 5)⁻¹ * (((n : ℝ) ^ 3) ^ 2 * (K * ((M : ℝ) ^ 2 * (δb * (2 * r ^ 2 + δb))) * K))
          ≤ (r ^ 5)⁻¹ * (((2 * r ^ 4) ^ 3) ^ 2 * (K * ((M : ℝ) ^ 2 * (δb * (2 * r ^ 2 + δb))) * K)) := by
            gcongr
        _ = errBound K A c₀ M r := by
            rw [errBound, ← hδb]
            field_simp
            ring
    rw [dist_eq_norm]
    calc ‖pairingOf Λ z r f₁ f₂ (latticeBM cf W₁ 1 ω) - L‖
        ≤ ‖pairingOf Λ z r f₁ f₂ (latticeBM cf W₁ 1 ω) - testPairing r f₂ (twoRes
            (hermitianBM (walkMatrix cf Λ) W₁ 1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            (hermitianBM (walkMatrix cf Λ) W₁ 1 ω - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹) f₁‖ +
          ‖testPairing r f₂ (twoRes
            (hermitianBM (walkMatrix cf Λ) W₁ 1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            (hermitianBM (walkMatrix cf Λ) W₁ 1 ω - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹) f₁ - L‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith [hd.trans herr]
  have hann := QD.Lib.AnnealedTransfer.measure_not_mem_le hW₁ hTm hRa
    (hell.mono fun cf hcf => hbad cf hcf) hgood hHc hmap
  have hgoodP : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) := by
    refine ae_mem_of_mixture hHc measurableSet_good ?_
    rw [hmap]
    filter_upwards [hell] with cf hcf
    exact QD.Lib.GoodAe.ae_good_hamLaw hPC' hc0 hc1 hcf.1 hcf.2 hM
  set N := {w | ¬ (QD.Lib.ResolventLimit.Good (H w) ∧
    UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φ w))} with hNdef
  have hN : P N = 0 := ae_iff.1 (hgoodP.and hΦ)
  have hsub : {w | ε ≤ dist (hsKernelPairing (Φ w) ((E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I) r f₁ f₂) L} ⊆
      {w | H w ∉ T} ∪ N := by
    intro w hw
    by_contra k
    rw [Set.mem_union, not_or] at k
    obtain ⟨hT1, hT2⟩ := k
    have hT1' : H w ∈ T := not_not.1 hT1
    obtain ⟨g, hcal⟩ := not_not.1 hT2
    rw [Set.mem_ofPred_eq, hzeq, hsKernelPairing_eq g hcal hzpos.ne' (hzero hf₁) (hzero hf₂)] at hw
    exact absurd hT1'.2 (not_lt.2 hw)
  have hrn : r ≤ (n : ℝ) := (le_self_pow₀ hr1 (by norm_num)).trans hn1
  have hnr : ENNReal.ofReal ((n : ℝ) ^ (-1 : ℝ)) ≤ ENNReal.ofReal (r ^ (-1 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr0 hrn (by norm_num))
  calc P {w | ε ≤ dist (hsKernelPairing (Φ w) ((E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I) r f₁ f₂) L}
      ≤ P ({w | H w ∉ T} ∪ N) := measure_mono hsub
    _ ≤ P {w | H w ∉ T} + P N := measure_union_le _ _
    _ ≤ (a + ENNReal.ofReal ((n : ℝ) ^ (-1 : ℝ))) + 0 := add_le_add hann hN.le
    _ ≤ a + ENNReal.ofReal (r ^ (-1 : ℝ)) := by
        rw [add_zero]
        exact add_le_add le_rfl hnr

end QD.DMIdentifyClaim
