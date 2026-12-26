module

public import QD.Proofs.PHomresp.Good

/-!
# Proposition 16.3: the event of the proposition on a good sample

`sample_good`: on a sample in the event of Lemma 16.7 (`QD.Lib.M11FailMeasurable.interiorGood`), where the facts on the
cube hold on the event of Lemma 16.5, the kernel of `B_J` is as in `EllipticClaim`, the correctors satisfy (16.30) and
(16.31) on the fixed cells, and `CommutatorClaim` holds, the event of `QD.PHomresp.Stmt` holds for the cube input
`cubeInputOf`, with `C = constC …`, `c = c_av/2`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PHomresp


variable {M : ℕ}

/-- **The event on a good sample.** -/
theorem sample_good (sol : UpperSolMap M) (E : ℝ) (ω : Input M) (a₀ : Site) (r : ℝ) {lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG : ℝ}
    {j : ℕ} {J : ℝ} (hJdef : J = lengthJ M B j)
    (hJ : 200 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hc : IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊))
    {cstar c₀ cav νh CI CA Cc CF Ck Cb ρ : ℝ} {Nk : ℕ} (hcst : 0 < cstar) (hc₀ : 0 < c₀) (hcav0 : 0 < cav)
    (hcav : cav ≤ 1 / 2) (hνh : νh = cav / (8 * ((Nk : ℝ) + 11)))
    (hI : QD.Lib.M11FailMeasurable.interiorGood lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG CI E j r a₀ sol ω)
    (hcube : ∀ 𝒢 : Finpartition (cube a₀ ⌈r ^ 4⌉₊),
      IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j (cube a₀ ⌈r ^ 4⌉₊) ⌈r ^ 4⌉₊ E 𝒢 [] →
      ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
      ∀ H' : Matrix (cube a₀ ⌈r ^ 4⌉₊ × Fin M) (cube a₀ ⌈r ^ 4⌉₊ × Fin M) ℂ,
        GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG ω.1 j E 𝒢 [] a e H' →
      ∀ g : cube a₀ ⌈r ^ 4⌉₊ → ℂ, IsPositiveBranch H' (walkMatrix ω.1 (cube a₀ ⌈r ^ 4⌉₊)) (timeOf J) E g →
        CubeFacts cstar CF M ω.1 a₀ ⌈r ^ 4⌉₊ J E H' g)
    (hδF : |CF| * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 / 2) (hκ1 : |CF| * (M : ℝ) ^ (-(0.90 : ℝ)) ≤ 1)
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
 :
    let Λ := cube a₀ ⌈r ^ 4⌉₊
    let S := walkMatrix ω.1 Λ
    let H' := cubeInputOf ω.1 ω.2 Λ (timeOf J)
    let C := constC Cb Ck Nk cstar c₀ CA CI Cc
    (∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
      let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
      let 𝒬 := slidingAverage Λ (ellOf J)
      let υ := massRatio g (vStarReal E)
      let T := slidingTransform 𝒬 υ
      let ϖ := transposeSum T
      let Cs := symPart (slidingComparison S 𝒬 (tauOf J) (vStarReal E) g G)
      IsUnit (1 + (tauOf J : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
      ∀ (ζ : ℂ) (f f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ζ‖ ≤ J ^ νh → c₀ * J ^ (-νh) ≤ ζ.re →
        IsTestFunctionWithin (J ^ νh) f → IsTestFunctionWithin (J ^ νh) f₂ →
        (∃! u : Λ → ℂ, IsCubeResponse r (tauOf J) Cs T ζ f u) ∧
        ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r (tauOf J) Cs T ζ f u → IsDecayingSolution A ρ ζ f ubar →
          let ubr : Λ → ℂ := fun x => sampleScaled r ubar x.1
          let avg : (Λ → ℂ) → ℂ := fun m =>
            ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, m x * sampleScaled r (fun y => f₂ y * ubar y) x.1
          scaledNorm r (u - ubr) + scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * ubr x) ≤ C * J ^ (-(cav / 2)) ∧
          ‖avg ϖ - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-(cav / 2)) ∧
          ‖avg (fun x => (υ x : ℂ)) - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-(cav / 2)) := by
  intro Λ S H' C
  subst hJdef
  obtain ⟨hex, ⟨𝒢, a, e, ha0, ha, he0, he, hd, hG⟩, hcmp⟩ := hI
  refine ⟨hex, fun g hg => ?_⟩
  have hCF := hcube 𝒢 hd a e ha0 ha he0 he _ hG g hg
  obtain ⟨hcmp1, hcmp2⟩ := hcmp g hg
  have hJ0 : 0 < lengthJ M B j := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hr
  refine ⟨hCF.1, fun ζ f f₂ hζ hζre hf hf₂ => ⟨?_, fun u ubar hu hubar => ?_⟩⟩
  · have hζ0 : 0 < ζ.re := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hJ0 _)) hζre
    exact unique_at hCF hδF hr0 hζ0 hcst f
  · exact bounds_at sol E _ ω a₀ r hJ hr hc hcst hc₀ hcav0 hcav hνh _ g hCF hδF hκ1 hcmp1 hcmp2 hker v w Sig Sig₀ Y Y₀ A
      hSig hres hmass hAvg Pt hPt hsmall hcomm ha1 hAn hAi hρ1 hρ2 hdec hCb hCb1 hζ hζre hf hf₂ hu hubar

end QD.PHomresp
