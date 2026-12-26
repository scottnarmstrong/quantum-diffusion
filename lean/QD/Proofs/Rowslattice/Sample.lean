module

public import QD.Proofs.Rowslattice.CoreMem
public import QD.Proofs.Rowslattice.ScaleNum
public import QD.Proofs.Rowslattice.Glue
public import QD.Defs.M13.Level

/-!
# Proposition 18.2, piece (a): membership in `T` at one sample, with the numerics discharged

proof of Proposition 18.2. `mem_T_at` is `mem_goodSet_of_events` with every numerical hypothesis derived from the level
(`J ≥ 2`, `J^{200} ≤ r`), the exponents (`RowExponents`), the cube (`Csupp r + n/3 + 2 ≤ n/2`), the cut bound of Proposition 15.1
at the
scale (`eventually_cut_le`), and the coefficient bound from x.rows-continuum (4) (`Cont4`) at the mesh matrices.
-/

@[expose] public section

open scoped Matrix NNReal ComplexOrder ContDiff

namespace QD.Rowslattice

variable {M : ℕ}

/-- **Membership in `T` at one sample.** -/
lemma mem_T_at {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {h : Mat M}
    (g : QD.Lib.ResolventLimit.Good h) {Hs : ℝ≥0 → Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ}
    (hH1 : (Hs 1).IsHermitian) {S : Matrix (cube a₀ n) (cube a₀ n) ℝ} {μc : MeasureTheory.Measure Cond}
    {r J ν₁ ν₂ cD ν a b CI Cl CK Cδ L ν₀ Cc cc bn Csupp lo hi : ℝ} {Lf : List (R3 → ℝ)}
    (hJ : 2 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hrow : RowExponents cD ν ν₁ ν₂) (hCI : 0 ≤ CI) (hCl : 0 ≤ Cl)
    (hbig : meshBig CI Cl CK Cδ ≤ J ^ (ν₂ / 20)) (hL0 : 0 < L) (hL : L ^ ν₀ ≤ J ^ (ν₂ / 20)) (hab : a ≤ b)
    (hn : Csupp * r + (n : ℝ) / 3 + 2 ≤ (n : ℝ) / 2)
    (hLf : ∀ f ∈ Lf, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁)
    (hcut : ∀ η R : ℝ, r ^ (-3 : ℝ) ≤ η → η ≤ 1 → (n : ℝ) / 3 ≤ R →
      Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) ≤ r ^ (-10 : ℝ))
    (hDof : ∀ E ∈ Set.Icc a b, (dofOf μc M J E).IsSymm ∧ IsLoewnerBetween lo hi (dofOf μc M J E))
    (hC4 : ∀ f ∈ Lf, Cont4 lo hi (J ^ (-(2 * ν₁))) (CK * J ^ (6 * (2 * ν₁))) f)
    (hbr : ∀ E ∈ energyMesh a b r, ∀ e ∈ meshList r J ν₁ E, e.2.1 ≠ 0 → ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s → s ≤ 1 →
      ∃ g : ℂ → cube a₀ n → ℂ, ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (g z))
    (hinit : ∀ E ∈ energyMesh a b r, (∃ gE : cube a₀ n → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE) ∧
      ∀ gE : cube a₀ n → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → ∀ z ∈ e.2.2, ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s →
        (s : ℝ) ≤ M7.finalTime n e.2.1 → ∀ g : cube a₀ n → ℂ, M4.IsStabilityBranch (Hs s) S s z g → ∀ x y : cube a₀ n,
          matOpNorm (block (shiftedResolvent (Hs s) S s z g -
            shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE) x y) ≤
              CI * J ^ (-(1 / 4 : ℝ)))
    (hlead : ∀ E ∈ energyMesh a b r, ∀ gE : cube a₀ n → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      let GE := shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
      ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
      ∀ up₁ up₂ : Bool,
      let sb : ℝ≥0 := (lastTime r J ν₂ e.2.1).toNNReal
      ∀ gb g1 : ℂ → cube a₀ n → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
        (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs 1) S 1 z (g1 z)) →
      let Gb₁ := M13.signedRes up₁ (shiftedResolvent (Hs sb) S sb z₁ (gb z₁))
      let Gb₂ := M13.signedRes up₂ (shiftedResolvent (Hs sb) S sb z₂ (gb z₂))
      let G1₁ := M13.signedRes up₁ (shiftedResolvent (Hs 1) S 1 z₁ (g1 z₁))
      let G1₂ := M13.signedRes up₂ (shiftedResolvent (Hs 1) S 1 z₂ (g1 z₂))
      ∀ f ∈ Lf, ∀ x₀ y : cube a₀ n, ∀ ψ₂ ψ₁ : cube a₀ n × Fin M → ℂ, (∀ a : cube a₀ n × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
        (∀ a : cube a₀ n × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      let fr : cube a₀ n → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
      let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
      (up₁ ≠ up₂ →
        let Dif := if up₁ then Gb₁ - Gb₂ else Gb₂ - Gb₁
        ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) *
            rowSolutionPair (dofOf μc M J E) r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x₀.1)‖ ≤
          Cl * J ^ (-(ν₂ / 5))) ∧
      (up₁ = up₂ → ‖lhs‖ ≤ Cl * J ^ (-(ν₂ / 5))))
    (hcutv : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → R ≤ (supDist p.1 y : ℝ)) →
        ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
            extendCubeVec ((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ))⁻¹ *ᵥ
              restrictToCube (cube a₀ n) ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
            extendCubeVec (((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ))⁻¹)ᴴ *ᵥ
              restrictToCube (cube a₀ n) ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖)
    (hbd : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ x ∈ siteBall (Csupp * r), ∀ E ∈ Set.Icc a b, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ etaOf J →
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
          latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x y) ≤ |Cδ| * J ^ (-(1 / 4 : ℝ)))
    (hlag : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x : Site, Site.norm x ≤ Csupp * r → ∃ Bxx : Matrix (Fin M) (Fin M) ℂ,
      IsBoundaryBlock Φ E x x Bxx ∧
      (matImPart Bxx - ((L ^ (-ν₀) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((3 * L ^ ν₀ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef) :
    h ∈ goodSet M (meshQ r J ν₁ (energyMesh a b r) (siteBall (Csupp * r)) (siteBall (r * J ^ ν₁)) Lf (dofOf μc M J))
      ((r ^ 2)⁻¹) (etaOf J) (J ^ (-(ν₂ / 10)) / 2) a b (|Cδ| * J ^ (-(1 / 4 : ℝ))) (siteBall (Csupp * r)) := by
  obtain ⟨hν₂, hν₂s, hν₁, -, h4, h20⟩ := hrow
  have hν₂s' : ν₂ ≤ 1 / 1000 := by have := hν₂s.trans_le (min_le_right _ _); norm_num at this ⊢; linarith
  have h12 : 200 * ν₁ ≤ ν₂ := by linarith
  have hν₁1 : ν₁ ≤ 1 := by norm_num at h4; linarith
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJr' : J ≤ r := (Real.self_le_rpow_of_one_le hJ1 (by norm_num)).trans hr
  have hr2 : 2 ≤ r := hJ.trans hJr'
  have hr0 : 0 < r := by linarith
  obtain ⟨-, hJr, hrη₀⟩ := scale_small hJ hν₁1 hr
  obtain ⟨-, hsb⟩ := scale_times (ν₁ := ν₁) (ν₂ := ν₂) hJ (by linarith) (by linarith) hr
  have hJνr : J ^ ν₁ ≤ r := (by simpa using Real.rpow_le_rpow_of_exponent_le hJ1 hν₁1 : J ^ ν₁ ≤ J).trans hJr'
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 3 := by positivity
  have hr10 : r ^ (-10 : ℝ) = (r ^ 10)⁻¹ := by
    rw [Real.rpow_neg hr0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hβ : Cc * (n : ℝ) ^ 4 * bn * ((r ^ 2)⁻¹) ^ (-2 : ℤ) * Real.exp (-(cc * ((n : ℝ) / 3) * (r ^ 2)⁻¹ / bn)) ≤
      r⁻¹ := by
    refine (hcut _ _ ?_ (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) le_rfl).trans ?_
    · rw [hr3]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    · rw [hr10]; exact inv_anti₀ hr0 (le_self_pow₀ (by linarith) (by norm_num))
  have hK : ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → η ≤ 1 →
      Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * ((n : ℝ) / 3) * η / bn)) ≤ (r ^ 10)⁻¹ := by
    intro η h1 h2
    rw [← hr10]
    refine hcut _ _ ?_ h2 le_rfl
    have k1 : r⁻¹ ≤ J ^ (-ν₁) := by
      rw [Real.rpow_neg hJ0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hJ0 _) hJνr
    have k3 : r⁻¹ ≤ r ^ 2 * η := k1.trans h1
    rw [hr3]
    calc (r ^ 3)⁻¹ = (r ^ 2)⁻¹ * r⁻¹ := by rw [← mul_inv]; ring
      _ ≤ (r ^ 2)⁻¹ * (r ^ 2 * η) := by gcongr
      _ = η := by field_simp
  have hEs : ∀ E ∈ energyMesh a b r, E ∈ Set.Icc a b := fun E hE => mem_Icc_of_mem_grid hab (by positivity) hE
  have hLfF : ∀ f ∈ Lf, ∀ u, ‖f u‖ ≤ J ^ ν₁ := fun f hf u => by
    have := (hLf f hf).2.2 0 (by norm_num) u
    rwa [norm_iteratedFDeriv_zero] at this
  have hLfW : ∀ f ∈ Lf, ∀ w ∉ siteBall (r * J ^ ν₁), (((sampleScaled r f w : ℝ)) : ℂ) = 0 :=
    fun f hf w hw => sampleScaled_eq_zero hr0 (hLf f hf).2.1 hw
  have hκn : ∀ E ∈ energyMesh a b r, ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → r ^ 2 * η ≤ J ^ ν₁ → ∀ w₁ w₂ : ℂ,
      w₁.im = η → w₂.im = η → ∀ up₁ up₂ : Bool, ∀ f ∈ Lf, ∀ u : R3,
        ‖rowSolutionPair (dofOf μc M J E) r (M13.signedParam up₁ w₁) (M13.signedParam up₂ w₂) f u‖ ≤
          |CK| * J ^ (12 * ν₁) := by
    intro E hE η h1 _ w₁ w₂ hw₁ hw₂ up₁ up₂ f hf u
    obtain ⟨hDs, hDl⟩ := hDof E (hEs E hE)
    have hη : 0 < η := by
      have k : 0 < r ^ 2 * η := (Real.rpow_pos_of_pos hJ0 _).trans_le h1
      exact (pos_iff_pos_of_mul_pos k).1 (by positivity)
    have hK0 : 0 ≤ |CK| * J ^ (12 * ν₁) := by positivity
    have habs : ∀ (up : Bool) (w : ℂ), w.im = η → |(M13.signedParam up w).im| = η := fun up w hw => by
      rw [im_signedParam, hw]; cases up <;> simp [abs_of_pos hη]
    have hθ : J ^ (-(2 * ν₁)) ≤ r ^ 2 * η := (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)).trans h1
    have hKle : CK * J ^ (6 * (2 * ν₁)) ≤ |CK| * J ^ (12 * ν₁) := by
      rw [show 6 * (2 * ν₁) = 12 * ν₁ by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _)
    exact norm_rowSolutionPair_le (cont4_mono (hC4 f hf) hKle) hK0 hDs hDl (r := r)
      (fun ho => by rw [re_r2_rowDelta ho (habs up₁ w₁ hw₁) (habs up₂ w₂ hw₂)]; exact hθ) u
  exact mem_goodSet_of_events g hH1 hJ1 hr hr2 hν₁ hν₂ h12 hν₂s' hCI hCl hbig hL0 hL hn0 hab hJr hrη₀ hEs
    (sites_in_cube hc hn) hLfF hLfW hsb hbr hinit hlead hcutv hβ hK hbd
    (fun Φ hΦ E hE x hx => hlag Φ hΦ E (hEs E hE) x (mem_siteBall.1 hx)) hκn

end QD.Rowslattice
