module

public import QD.Proofs.M8DampingClaim.MainStretchSetup
public import QD.Proofs.M8DampingClaim.MainUnionMem

/-!
# Main part of (13.21): a sample off the exceptional sets is not bad

One sample `ω` of the stretch: off the null set `N` of `exists_stretchStop` (the clause `hoffω`: the stop is not before a time up
to which the free path stays in the good set, and the input is the free path), with the shortened bound of Lemma 7.12 at
the level `v` along the stop (`hmom`, for the selected branch) and the damped supremum `Δᵢ ≤ δ`, the sample is not in
`stretchBad` (`MainUnion`): its states on `[s_a, t]` lie in the good set (`mem_levelSet_of_reached` with `Q₀ = stretchQ`), so
`σ ≥ t` and the input is the comparison path there; the selected branch is the statement's upper solution (`branchSel_eq`), and
`ε₃ ≤ 1` turns the bound into the one of `stretchBad` (`bound_of_moment`).

**Names.** `bound_of_moment`, `bad_facts` (the start of a bad sample is in the good set, and
the exclusion). `displacementError_nonneg` is that of `MainUnionMem`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal ComplexConjugate ENNReal

namespace QD.M8DampingClaim

open QD.Lib.M8Stretch

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The shortened bound with `ε₃ ≤ 1` and `Δᵢ ≤ δ` gives the bound of `stretchBad`. -/
lemma bound_of_moment {m m₀ td v ε₃ δ : ℝ} {D : ℝ≥0∞} (htd : 0 ≤ td) (hm₀ : 0 ≤ m₀) (hv : 0 ≤ v) (hε0 : 0 ≤ ε₃)
    (hε : ε₃ ≤ 1) (hδ : 0 ≤ δ)
    (h : ENNReal.ofReal m ≤
      ENNReal.ofReal (Real.exp (-101 * td) * m₀ + (1 - Real.exp (-101 * td)) / 101 * (10 * v + ε₃)) + D)
    (hD : D ≤ ENNReal.ofReal δ) :
    m ≤ Real.exp (-(101 * td)) * m₀ + (1 - Real.exp (-(101 * td))) / 101 * (10 * v + 1) + δ := by
  rw [neg_mul] at h
  have he1 : Real.exp (-(101 * td)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 < Real.exp (-(101 * td)) := Real.exp_pos _
  have hc0 : 0 ≤ (1 - Real.exp (-(101 * td))) / 101 := div_nonneg (by linarith) (by norm_num)
  have hA : 0 ≤ Real.exp (-(101 * td)) * m₀ + (1 - Real.exp (-(101 * td))) / 101 * (10 * v + ε₃) :=
    add_nonneg (mul_nonneg he0.le hm₀) (mul_nonneg hc0 (by linarith))
  have h1 := le_add_of_ofReal_le h hD hA hδ
  have h2 := mul_le_mul_of_nonneg_left (show 10 * v + ε₃ ≤ 10 * v + 1 by linarith) hc0
  linarith

variable {cstar : ℝ} {c : Cond} {n : ℕ} {ℓin E' η A' μ R K d Fc n' bT : ℝ} {χ : (Fin 3 → ℝ) → ℝ} {qstar : ℕ}
  {sa sb : ℝ≥0}

/-- **A bad sample** starts in the good set, and is excluded off the exceptional sets (see the module docstring). -/
theorem bad_facts (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {qpol : ℕ} (hL : 1 ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ}
    (hj : j ≤ M8.jFin ℓ ℓin) (hz : M8.param E ℓ j = ⟨E', η⟩) (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) {Ω : Type}
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : Ω → ℕ → Λ → ℂ} (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) {i : Fin 3}
    {v δ ε₃ : ℝ} (hv0 : 0 ≤ v) (hε0 : 0 ≤ ε₃) (hε : ε₃ ≤ 1) (hδ : 0 ≤ δ) {ω : Ω}
    (hbad : ω ∈ stretchBad (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar
      (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Ytilde g₀ sa sb j i v δ) :
    ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa : Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchSet c sa sb E' η n R μ ℓin d qstar v ∧
    ∀ (σω : ℝ≥0) (Dω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Hω : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    (∀ s, sa ≤ s → s ≤ sb →
      (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
          stretchSet c sa sb E' η n R μ ℓin d qstar v) →
      s ≤ σω ∧ Dω = hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) ∧
        ∀ t, Hω t = freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω) →
    ∀ D : ℝ≥0∞, D ≤ ENNReal.ofReal δ →
    (∀ t : ℝ≥0, sa ≤ t → t ≤ σω →
      ENNReal.ofReal (displacementError (1 - t) η i
        (twoRes (shiftedResolvent (Hω t) (walkMatrix c Λ) t ⟨E', η⟩ (branchSel (walkMatrix c Λ) t ⟨E', η⟩ (Hω t)))
          (shiftedResolvent (Hω t) (walkMatrix c Λ) t ⟨E', η⟩ (branchSel (walkMatrix c Λ) t ⟨E', η⟩ (Hω t)))ᴴ)
        (walkKernel (walkMatrix c Λ) t (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩)))) ≤
      ENNReal.ofReal (Real.exp (-101 * M3.dampingTime (fun r => heightLength (1 - r) η) sa t) *
          displacementError (1 - sa) η i
            (twoRes (shiftedResolvent (Hω sa) (walkMatrix c Λ) sa ⟨E', η⟩
                (branchSel (walkMatrix c Λ) sa ⟨E', η⟩ (Hω sa)))
              (shiftedResolvent (Hω sa) (walkMatrix c Λ) sa ⟨E', η⟩
                (branchSel (walkMatrix c Λ) sa ⟨E', η⟩ (Hω sa)))ᴴ)
            (walkKernel (walkMatrix c Λ) sa (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) +
        (1 - Real.exp (-101 * M3.dampingTime (fun r => heightLength (1 - r) η) sa t)) / 101 * (10 * v + ε₃)) + D) → False := by
  obtain ⟨t, hsat, htb, hRR, hrat, ga, gt, ustar, hga, hgt, hmin, hstar, hnot⟩ := hbad
  have hM : 0 < M := hn.one_le_M
  have hη := hn.eta_pos
  have heta : M8.eta ℓ j = η := by
    have h := congrArg Complex.im hz
    simpa [M8.param] using h
  rw [hz] at hga hgt
  rw [heta] at hrat
  unfold pathErr at hnot hstar
  rw [hz, heta, QD.Lib.Semicircle.scStieltjes_conj] at hnot
  have hstar' : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ t → ∀ g', IsUpperSolution (M8.comparisonPath ℓ ℓin
      (fun s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) (Ytilde ω) u) (walkMatrix c Λ) u ⟨E', η⟩ g' →
      ∀ i' : Fin 3, displacementError (1 - u) η i'
        (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω)
            (Ytilde ω) u) (walkMatrix c Λ) u ⟨E', η⟩ g')
          (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω)
            (Ytilde ω) u) (walkMatrix c Λ) u ⟨E', η⟩ g')ᴴ)
        (walkKernel (walkMatrix c Λ) u (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) ≤ ustar := by
    intro u hu hut g' hg' i'
    have h := hstar u hu hut g' (by rw [hz]; exact hg') i'
    rwa [hz, QD.Lib.Semicircle.scStieltjes_conj] at h
  have hHu : ∀ u, (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω)
      (Ytilde ω) u).IsHermitian := fun u =>
    isHermitian_comparisonPath hL (fun s => isHermitian_hermitianBM _ What _ ω) (hYH ω) u
  have hQ₀ := stretchQ_of_clauses (𝒬 := 𝒬) (μ := μ) (qpol := qpol) (qmax := M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa))
    hstab hc0 hc1 hbox hc hdeg hM hj hz hη.le hn.ell_pos hn.d_pos (Nat.le_add_right _ _)
  have hmem : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ t →
      (u, (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) u : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchSet c sa sb E' η n R μ ℓin d qstar v := fun u hu hut =>
    mem_levelSet_of_reached (Hhat := hatPath (walkMatrix c Λ) What ω) (Ytilde := Ytilde ω) (g₀ := g₀ ω)
      hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz hη hn.eta_le hn.re_le hn.A_lt
      (by linarith [hn.mu_le]) hRb hRi hn.sb_lt.le hn.h_le_n hcons hn.start_le hQ₀
      (isHermitian_hermitianBM _ What _ ω) hHu hsat htb hRR hrat hmin hstar' hu hut
  have ht0 : 0 ≤ t := sa.2.trans hsat.le
  refine ⟨hmem sa le_rfl hsat.le, fun σω Dω Hω hoffω D hD hmom => ?_⟩
  have hfp : ∀ u : ℝ≥0, sa ≤ u → (u : ℝ) < sb → freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa u ω =
      M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) u := fun u hu hub => by
    rw [comparisonPath_stretch hL hcons (NNReal.coe_le_coe.2 hu) hub, freePath, corrConst]
    simp only [hatPath_coe]
  have hst : sa ≤ t.toNNReal := (Real.le_toNNReal_iff_coe_le ht0).2 hsat.le
  have htb' : t.toNNReal ≤ sb := Real.toNNReal_le_iff_le_coe.2 htb.le
  obtain ⟨hσ, -, hH⟩ := hoffω t.toNNReal hst htb' fun u hu hut => by
    have hut' : (u : ℝ) ≤ t := (Real.le_toNNReal_iff_coe_le ht0).1 hut
    rw [hfp u hu (hut'.trans_lt htb)]
    exact hmem u (NNReal.coe_le_coe.2 hu) hut'
  have h1 := hmom t.toNNReal hst hσ
  have hsb : (sa : ℝ) < sb := hsat.trans htb
  rw [hH, hH, hfp _ hst (by rw [Real.coe_toNNReal _ ht0]; exact htb), hfp sa le_rfl hsb,
    Real.coe_toNNReal _ ht0] at h1
  have et : branchSel (walkMatrix c Λ) t ⟨E', η⟩
      (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) t) = gt :=
    branchSel_eq hstab hc0 hc1 hbox hc hdeg hM (hHu t) ht0 (htb.le.trans hn.sb_lt.le) (Or.inl hgt)
  have ea : branchSel (walkMatrix c Λ) sa ⟨E', η⟩
      (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa) = ga :=
    branchSel_eq hstab hc0 hc1 hbox hc hdeg hM (hHu sa) sa.2 (hsb.le.trans hn.sb_lt.le) (Or.inl hga)
  rw [et, ea] at h1
  have htd : 0 ≤ M3.dampingTime (fun r => heightLength (1 - r) η) sa t :=
    intervalIntegral.integral_nonneg hsat.le fun _ _ => sq_nonneg _
  exact hnot (bound_of_moment htd (displacementError_nonneg (by linarith [hn.sb_lt]) _ _ _) hv0 hε0 hε hδ h1 hD)

end QD.M8DampingClaim
