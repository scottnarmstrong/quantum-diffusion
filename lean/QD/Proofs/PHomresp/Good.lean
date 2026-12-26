module

public import QD.Proofs.PHomresp.Thresh
public import QD.Proofs.PHomresp.CubeAt
public import QD.Lib.M11FailMeasurable

/-!
# Proposition 16.3: the three bounds on a good sample, with the final constants (proof of Proposition 16.3)

`bounds_at`: on a sample where the facts on the cube (`CubeFacts`), Lemma 16.7, the kernel of `B_J`, the correctors
with (16.30) and (16.31) on fixed cells, and `CommutatorClaim` hold, for `|ζ| ≤ J^{ν_h}`, `Re ζ ≥ c₀J^{-ν_h}` and tests
within `J^{ν_h}`, the three bounds of (the response bounds) hold with `C = constC …` and `c = c_av/2`, `ν_h = c_av/(8(N + 11))`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ}

/-- The final constant. -/
noncomputable def constC (Cb Ck : ℝ) (Nk : ℕ) (cstar c₀ CA CI Cc : ℝ) : ℝ :=
  2 ^ 40 * bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ ^ 4 *
    (6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0)

lemma decayBound_le {N : ℕ} {P P' : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (h : DecayBound N P F) (hP : P ≤ P') : DecayBound N P' F :=
  fun m hm y => (h m hm y).trans (mul_le_mul_of_nonneg_right hP (zpow_nonneg (by positivity) _))

/-- The size `Λ` of Proposition 16.2 in powers of `X = J^{ν_h}`. -/
lemma lam_le {X K ρ c₀ cstar : ℝ} {ζ : ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ} (hX : 1 ≤ X) (hK : K ≤ X) (hζ : ‖ζ‖ ≤ X)
    (hre : c₀ / X ≤ ζ.re) (hc₀ : 0 < c₀) (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 2) (hAn : matOpNorm A ≤ 9)
    (hAi : matOpNorm A⁻¹ ≤ 2 / cstar) (hc : 0 < cstar) :
    1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹) ≤ (17 + 1 / c₀ + 2 / cstar) * X := by
  have hX0 : 0 < X := by linarith
  have hre0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) hre
  have h1 : ζ.re⁻¹ ≤ X / c₀ := by
    rw [inv_le_comm₀ hre0 (by positivity), inv_div]
    exact hre
  have h2 : ρ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h3 : X / c₀ = 1 / c₀ * X := by ring
  have h4 : 2 / cstar ≤ 2 / cstar * X := le_mul_of_one_le_right (by positivity) hX
  have h5 : 0 ≤ 1 / c₀ := by positivity
  linarith

/-- **The three bounds on a good sample.** -/
theorem bounds_at (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (a₀ : Site) (r : ℝ)
    (hJ : 200 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hc : IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊))
    {cstar c₀ cav νh CI CA Cc CF Ck Cb ρ : ℝ} {Nk : ℕ} (hcst : 0 < cstar) (hc₀ : 0 < c₀) (hcav0 : 0 < cav)
    (hcav : cav ≤ 1 / 2) (hνh : νh = cav / (8 * ((Nk : ℝ) + 11)))
    (H' : Matrix (cube a₀ ⌈r ^ 4⌉₊ × Fin M) (cube a₀ ⌈r ^ 4⌉₊ × Fin M) ℂ) (g : cube a₀ ⌈r ^ 4⌉₊ → ℂ)
    (hCF : CubeFacts cstar CF M ω.1 a₀ ⌈r ^ 4⌉₊ J E H' g)
    (hδF : |CF| * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 / 2) (hκ1 : |CF| * (M : ℝ) ^ (-(0.90 : ℝ)) ≤ 1)
    (hint : ∀ P P' : EdgeScalarField Site,
      (∀ x c, P x c ≠ 0 → x ∈ cube a₀ ⌈r ^ 4⌉₊ ∧ ∀ y : Site, y ∉ cube a₀ ⌈r ^ 4⌉₊ → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)) →
      (∀ x c, P' x c ≠ 0 → x ∈ cube a₀ ⌈r ^ 4⌉₊) →
      |cubeB ω.1 a₀ ⌈r ^ 4⌉₊ J E H' g P' P - statFormB sol E J ω P' P| ≤
        CI * J ^ (-3 : ℝ) * cubeNorm (cube a₀ ⌈r ^ 4⌉₊) P' * fnorm P)
    (hmassI : ∀ x : cube a₀ ⌈r ^ 4⌉₊,
      (x.1 ∈ cube a₀ ⌈r ^ 4⌉₊ ∧ ∀ y : Site, y ∉ cube a₀ ⌈r ^ 4⌉₊ → J ^ (102 : ℝ) ≤ (supDist x.1 y : ℝ)) →
      |(transposeSum (slidingTransform (slidingAverage (cube a₀ ⌈r ^ 4⌉₊) (ellOf J)) (massRatio g (vStarReal E))) x).re -
        auxMass sol E J ω x.1| ≤ CI * J ^ (-3 : ℝ))
    (hker : KernelFacts sol E J ω)
    (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hmass : ∀ ω', auxMass sol E J ω' 0 - ρ = fieldDiv inputShift Sig₀ ω' + Y₀ ω')
    (hAvg : ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          (⌈J ^ (120 : ℝ)⌉₊ : ℝ)⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) +
          (⌈J ^ (120 : ℝ)⌉₊ : ℝ)⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          (⌈J ^ (120 : ℝ)⌉₊ : ℝ)⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ CA)
    (Pt : Finpartition (cube a₀ ⌈r ^ 4⌉₊)) (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt)
    (hsmall : ∀ Q ∈ Pt.parts,
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤
        CA * J ^ (-cav))
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Yf : Site → ℝ) (K : ℝ), (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Yf x - Yf y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Yf p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    (ha1 : ∀ i j, |A i j| ≤ 1) (hAn : matOpNorm A ≤ 9) (hAi : matOpNorm A⁻¹ ≤ 2 / cstar)
    (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    (hdec : ∀ (K : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ), IsTestFunctionWithin K f → ∀ ζ : ℂ, 0 < ζ.re → ∀ ubar : EuclideanSpace ℝ (Fin 3) → ℂ,
      IsDecayingSolution A ρ ζ f ubar → ContDiff ℝ 4 ubar ∧
        DecayBound 4 (Ck * (1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)) ^ Nk) ubar)
    (hCb : ∀ k ≤ 3, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ Cb) (hCb1 : 1 ≤ Cb)
    {ζ : ℂ} {f f₂ ubar : EuclideanSpace ℝ (Fin 3) → ℂ} {u : cube a₀ ⌈r ^ 4⌉₊ → ℂ} (hζ : ‖ζ‖ ≤ J ^ νh) (hζre : c₀ * J ^ (-νh) ≤ ζ.re)
    (hf : IsTestFunctionWithin (J ^ νh) f) (hf₂ : IsTestFunctionWithin (J ^ νh) f₂)
    (hu : IsCubeResponse r (tauOf J) (symPart (slidingComparison (walkMatrix ω.1 (cube a₀ ⌈r ^ 4⌉₊))
      (slidingAverage (cube a₀ ⌈r ^ 4⌉₊) (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H' (walkMatrix ω.1 (cube a₀ ⌈r ^ 4⌉₊)) (timeOf J) (E : ℂ) g)))
      (slidingTransform (slidingAverage (cube a₀ ⌈r ^ 4⌉₊) (ellOf J)) (massRatio g (vStarReal E))) ζ f u)
    (hubar : IsDecayingSolution A ρ ζ f ubar) :
    let T := slidingTransform (slidingAverage (cube a₀ ⌈r ^ 4⌉₊) (ellOf J)) (massRatio g (vStarReal E))
    let C := constC Cb Ck Nk cstar c₀ CA CI Cc
    scaledNorm r (u - fun x => sampleScaled r ubar x.1) +
        scaledNorm r (T *ᵥ u - fun x => (massRatio g (vStarReal E) x : ℂ) * sampleScaled r ubar x.1) ≤
      C * J ^ (-(cav / 2)) ∧
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube a₀ ⌈r ^ 4⌉₊, transposeSum T x * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
        (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-(cav / 2)) ∧
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube a₀ ⌈r ^ 4⌉₊, (massRatio g (vStarReal E) x : ℂ) *
        sampleScaled r (fun y => f₂ y * ubar y) x.1 - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-(cav / 2)) := by
  intro T C
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have h8 : 0 < 8 * ((Nk : ℝ) + 11) := by positivity
  have hν0 : 0 ≤ νh := by rw [hνh]; positivity
  have hν1 : νh ≤ 1 := by
    rw [hνh, div_le_one h8]
    have : (0 : ℝ) ≤ Nk := Nat.cast_nonneg _
    linarith
  obtain ⟨hr1, hℓ, hgeo1, hgeo2, hKr, -, -⟩ := geo_facts hJ hr hν1
  have hr0 : 0 < r := by linarith
  have hX : 1 ≤ J ^ νh := Real.one_le_rpow hJ1 hν0
  have hX0 : 0 < J ^ νh := by linarith
  have hre : c₀ / J ^ νh ≤ ζ.re := by
    rw [Real.rpow_neg hJ0.le] at hζre
    rwa [div_eq_mul_inv]
  have hζ0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) hre
  obtain ⟨-, ⟨L, hsplit, hweq⟩, hell, hT, hϖ, hκ⟩ := hCF
  obtain ⟨Bc, hBc⟩ := QD.Lib.M11FailMeasurable.cube_exists_bilin ω.1 a₀ ⌈r ^ 4⌉₊ J
    (realOnSites (cubeRemainder (walkMatrix ω.1 (cube a₀ ⌈r ^ 4⌉₊)) (slidingAverage (cube a₀ ⌈r ^ 4⌉₊) (ellOf J))
      (tauOf J) (vStarReal E) g (shiftedResolvent H' (walkMatrix ω.1 (cube a₀ ⌈r ^ 4⌉₊)) (timeOf J) (E : ℂ) g)))
  -- the constants made nonnegative
  have hCA' : 0 ≤ max CA 0 := le_max_right _ _
  have hCI' : 0 ≤ max CI 0 := le_max_right _ _
  have hCc' : 0 ≤ max Cc 0 := le_max_right _ _
  have hJ3 : 0 ≤ J ^ (-3 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hJc : 0 ≤ J ^ (-cav) := Real.rpow_nonneg hJ0.le _
  have hεI : 0 ≤ max CI 0 * J ^ (-3 : ℝ) := mul_nonneg hCI' hJ3
  have hCIJ : CI * J ^ (-3 : ℝ) ≤ max CI 0 * J ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ3
  have hint' : ∀ P P' : EdgeScalarField Site,
      (∀ x c, P x c ≠ 0 → x ∈ cube a₀ ⌈r ^ 4⌉₊ ∧ ∀ y : Site, y ∉ cube a₀ ⌈r ^ 4⌉₊ → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)) →
      (∀ x c, P' x c ≠ 0 → x ∈ cube a₀ ⌈r ^ 4⌉₊) →
      |cubeB ω.1 a₀ ⌈r ^ 4⌉₊ J E H' g P' P - statFormB sol E J ω P' P| ≤
        max CI 0 * J ^ (-3 : ℝ) * cubeNorm (cube a₀ ⌈r ^ 4⌉₊) P' * fnorm P := fun P P' h1 h2 =>
    (hint P P' h1 h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCIJ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  have hmassI' := fun x hx => (hmassI x hx).trans hCIJ
  have hsmall' := fun Q hQ => (hsmall Q hQ).trans (mul_le_mul_of_nonneg_right (le_max_left CA 0) hJc)
  have hAvg' := fun Q hQ => (hAvg Q hQ).trans (le_max_left CA 0)
  have hcomm' : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Yf : Site → ℝ) (K : ℝ), 0 ≤ K →
        (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Yf x - Yf y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Yf p) ≤
        max Cc 0 * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p := fun qlo qhi hQ Yf K hK hL p => by
    refine (hcomm qlo qhi hQ Yf K hL p).trans ?_
    have h0 : 0 ≤ J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hJ0.le _) hK) (boxRms_nonneg _ _)
    have := mul_le_mul_of_nonneg_right (le_max_left Cc 0) h0
    linarith [this]
  have hRc : (0 : ℝ) < (⌈J ^ (120 : ℝ)⌉₊ : ℝ) := by
    have : 1 ≤ J ^ (120 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    exact_mod_cast Nat.ceil_pos.2 (by linarith : (0 : ℝ) < J ^ (120 : ℝ))
  have hκ0 : 0 ≤ |CF| * (M : ℝ) ^ (-(0.90 : ℝ)) := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- the decay of `ū`
  obtain ⟨hu4, hDu0⟩ := hdec (J ^ νh) f hf ζ hζ0 ubar hubar
  have hlam := lam_le hX le_rfl hζ hre hc₀ hρ1 hρ2 hAn hAi hcst
  have hA0 : 0 ≤ matOpNorm A := norm_nonneg _
  have hA0' : 0 ≤ matOpNorm A⁻¹ := norm_nonneg _
  have hlam0 : 0 ≤ 1 + J ^ νh + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹) := by
    have i1 : 0 ≤ ζ.re⁻¹ := inv_nonneg.2 hζ0.le
    have i2 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
    have i3 : 0 ≤ ‖ζ‖ := norm_nonneg _
    linarith
  have hPu : Ck * (1 + J ^ νh + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)) ^ Nk ≤
      max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk * (J ^ νh) ^ Nk := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hlam0 hlam Nk) (pow_nonneg hlam0 _) (le_max_right _ _)
  have hDu := decayBound_le hDu0 hPu
  have hCp : 0 ≤ max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk := mul_nonneg (le_max_right _ _) (by positivity)
  have hPu0 : 0 ≤ max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk * (J ^ νh) ^ Nk := mul_nonneg hCp (by positivity)
  -- the large and small factors
  obtain ⟨hZ1, hP, hPuZ, hζZ, hm0, hm, hKK, hPh, hK5⟩ := bigs (K := J ^ νh) (N := Nk) (Cb := Cb) hX hX0.le le_rfl hζ hre hPu0
    le_rfl hCp (by linarith) hcst hc₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12⟩ := smalls (r := r) hJ1 hr hcav0 hcav hCA' hCI' hCc'
  have hε₀ : 0 ≤ (6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-cav) := by positivity
  have hνc : 4 * ((Nk : ℝ) + 11) * νh ≤ cav / 2 := by
    rw [hνh]
    field_simp
    linarith
  have hfin := final_le (Kb := bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀) hJ1 hνc
    (Csm := 6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) (by positivity)
  have hCdef : C * J ^ (-(cav / 2)) = 2 ^ 40 * bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ ^ 4 *
      (6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-(cav / 2)) := rfl
  have hρ' : |ρ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hZ2 : (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 2 ≤
      (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 4 :=
    pow_le_pow_right₀ hZ1 (by norm_num)
  have hZε : (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 2 *
      ((6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-cav)) ≤
      (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 4 *
      ((6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-cav)) :=
    mul_le_mul_of_nonneg_right hZ2 hε₀
  have hZ4 : 0 ≤ (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 2 *
      ((6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-cav)) := by positivity
  refine ⟨?_, ?_⟩
  · have hdu := det_u sol E J ω a₀ ⌈r ^ 4⌉₊ r (ellOf J) hc hJ1 hr1 hℓ hgeo1 hgeo2 _ Bc hBc hcst hell hεI hint'
      (massRatio g (vStarReal E)) hmassI' hker.1 hker.2.1 hker.2.2.1 hker.2.2.2 v w Sig Sig₀ Y Y₀ A ρ ha1 hSig hres hmass hRc
      hAvg' Pt hPt hsmall' hCc' hcomm' hδF hT hϖ hκ0 hκ hCb hu4 hDu hX0.le hKr hζ0 hubar.2.1 hf hsplit
      ((hweq r hr0 ζ f u).2 hu)
    have hE := errU_le (ℓ := ellOf J) (cst := cstar) (Cc := max Cc 0) (Cb := Cb) hr0 hJ0.le hZ1 hε₀ hεI hCA' hRc.le
      (mul_nonneg hCA' hJc) hCc' hκ1 (by linarith) hPu0 hX0.le hm0 hP hPuZ hζZ hρ' hm hKK h1 h2 h3 h4 h5 h6 h7 h9 h10 h11
      h12
    refine le_trans hdu (hE.trans ?_)
    rw [hCdef]
    exact hfin
  · obtain ⟨hm1, hm2⟩ := det_mass sol E J ω a₀ ⌈r ^ 4⌉₊ r (ellOf J) hc hJ1 hr1 hℓ hgeo1 hgeo2 hεI
      (massRatio g (vStarReal E)) hmassI' hker.2.2.2 v w Sig Sig₀ Y Y₀ ρ hmass hRc hAvg' Pt hPt hsmall' hκ0 hκ hu4 hDu
      hX0.le hKr hf₂
    obtain ⟨hM1, hM2⟩ := errM_le (ℓ := ellOf J) hr0 hZ1 hε₀ hCA' hRc.le (mul_nonneg hCA' hJc) hκ1 hPu0 hX0.le hPh
      hK5 hρ' h4 h5 h7 h10 h11
    have hfin' : ∀ k : ℝ, k ≤ 2 ^ 40 →
        k * (bigK Cb (max Ck 0 * (17 + 1 / c₀ + 2 / cstar) ^ Nk) cstar c₀ * (J ^ νh) ^ (Nk + 11)) ^ 2 *
          ((6 + 4 * max CA 0 + max CI 0 * max CA 0 + max Cc 0 * max CA 0 + max CI 0) * J ^ (-cav)) ≤
        C * J ^ (-(cav / 2)) := fun k hk => by
      rw [hCdef]
      refine le_trans ?_ hfin
      rw [mul_assoc, mul_assoc (2 ^ 40)]
      exact mul_le_mul hk hZε hZ4 (by norm_num)
    refine ⟨le_trans hm1 (hM1.trans (hfin' _ (by norm_num))), le_trans hm2 (hM2.trans (hfin' _ (by norm_num)))⟩

/-- **The cube equation has a unique solution.** -/
theorem unique_at {cstar CF J E r : ℝ} {cf : Cond} {a₀ : Site} {n : ℕ} {H' : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ}
    {g : cube a₀ n → ℂ} {ζ : ℂ} (hCF : CubeFacts cstar CF M cf a₀ n J E H' g)
    (hδF : |CF| * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 / 2) (hr : 0 < r) (hζ : 0 < ζ.re) (hcst : 0 < cstar) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    ∃! u : cube a₀ n → ℂ, IsCubeResponse r (tauOf J) (symPart (slidingComparison (walkMatrix cf (cube a₀ n))
      (slidingAverage (cube a₀ n) (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H' (walkMatrix cf (cube a₀ n)) (timeOf J) (E : ℂ) g)))
      (slidingTransform (slidingAverage (cube a₀ n) (ellOf J)) (massRatio g (vStarReal E))) ζ f u := by
  obtain ⟨-, ⟨L, hsplit, hweq⟩, hell, -, hϖ, -⟩ := hCF
  obtain ⟨Bc, hBc⟩ := QD.Lib.M11FailMeasurable.cube_exists_bilin cf a₀ n J
    (realOnSites (cubeRemainder (walkMatrix cf (cube a₀ n)) (slidingAverage (cube a₀ n) (ellOf J))
      (tauOf J) (vStarReal E) g (shiftedResolvent H' (walkMatrix cf (cube a₀ n)) (timeOf J) (E : ℂ) g)))
  have hϖ1 : ∀ x, 1 / 2 ≤ (transposeSum (slidingTransform (slidingAverage (cube a₀ n) (ellOf J))
      (massRatio g (vStarReal E))) x).re := fun x => by
    have h1 := (Complex.abs_re_le_norm _).trans (hϖ x)
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    linarith
  have hsrc0 : cubeSource (slidingTransform (slidingAverage (cube a₀ n) (ellOf J)) (massRatio g (vStarReal E))) r
      (0 : EuclideanSpace ℝ (Fin 3) → ℂ) = 0 := by
    unfold cubeSource sampleScaled
    simp only [Pi.zero_apply]
    exact Matrix.mulVec_zero _
  exact existsUnique_solution hBc hr hcst hζ (fun P => (hell P).1) (fun x => transposeSum_im _ _ x) hϖ1 hsplit
    (fun u₁ u₂ => map_sub L u₁ u₂) (0 : EuclideanSpace ℝ (Fin 3) → ℂ) hsrc0 (fun f u => hweq r hr ζ f u) f

end QD.PHomresp
