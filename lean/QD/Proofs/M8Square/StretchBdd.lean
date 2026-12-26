module

public import QD.Proofs.M8Square.StretchPack
public import QD.Proofs.M8Square.ChainBound

/-!
# Lemma 13.10, item (1''): the bound of `Vset`

Source: (the absorption needs `b_* < ∞`). Inside a stretch, up to its stop `ρ`, the free path
stays in `stretchF` (the live conjunct of `stretch_pack`), where `‖G‖ ≤ η⁻¹`, so `φ_j ≤ K_j` with `K_j` depending only on
`Λ_obs`, `C_f`, `η_j` (`exists_phi_bound`): `exists_stretchVal_le`. Hence `E[1_A 1_{t ≤ ρ} φ_j(t)] ≤ K_j`
(`integral_live_le`), uniformly in the stretch and in `t`; so `Vset` is bounded (`bddAbove_vset`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`φ_j` is bounded on `stretchF`**, by a constant independent of the stretch. -/
theorem exists_stretchVal_le (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {A' E ℓ ℓin μ : ℝ} (hA' : A' < 2) (hre : |√(M8.finTime ℓ) * E| ≤ A') (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin)
    (hμ : μ ≤ 1 / 4) (Λobs : Finset (Fin 3 → ℤ)) (Cf : ℝ) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) (hη : 0 < M8.eta ℓ j)
    (hη1 : M8.eta ℓ j ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ (n : ℕ) (sa sb : ℝ≥0), M8.startTime ℓin ≤ sa → (sb : ℝ) ≤ 1 →
      ∀ (t : ℝ≥0) (H D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        ((t : ℝ), (H : Λ × Fin M → Λ × Fin M → ℂ), (D : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb →
        stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ t H ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_phi_bound (M := M) (QD.indicator Λobs) Cf (1 + M8.eta ℓ j) (M8.eta ℓ j)⁻¹
  refine ⟨K, hK0, fun n sa sb hsa hb1 t H D hp => ?_⟩
  obtain ⟨h0, h1, -, hG, -⟩ := live_norms hstab hc0 hc1 hbox hc hdeg hM hA' hre hη hη1 hLA hμ hsa hb1
    (mem_stretchF.1 hp j hj)
  exact (le_abs_self _).trans (hK _ _ h0 h1 hG)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The value before the stop has expectation at most `K`** on `A`, if it lies in `[0, K]` on `A` off a null set. -/
theorem integral_live_le [IsProbabilityMeasure P] {N A : Set Ω} (hN : P N = 0) {V : Ω → ℝ} {ρ : Ω → ℝ≥0} {t : ℝ≥0}
    {K : ℝ} (hK : 0 ≤ K) (hV : ∀ ω ∈ A, ω ∉ N → t ≤ ρ ω → V ω ≤ K) :
    ∫ ω, A.indicator (fun ω => if t ≤ ρ ω then V ω else 0) ω ∂P ≤ K := by
  have hae : ∀ᵐ ω ∂P, A.indicator (fun ω => if t ≤ ρ ω then V ω else 0) ω ≤ K := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      split_ifs with ht
      · exact hV ω hωA hω ht
      · exact hK
    · rw [Set.indicator_of_notMem hωA]
      exact hK
  by_cases hint : Integrable (A.indicator (fun ω => if t ≤ ρ ω then V ω else 0)) P
  · refine (integral_mono_ae hint (integrable_const K) hae).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint]
    exact hK

/-- **`Vset` is bounded** if each parameter's values are bounded uniformly in the stretch and the time. -/
theorem bddAbove_vset {K jf : ℕ} {E' : ℕ → Set Ω} {a : ℕ → ℝ≥0} {w : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {Kj : ℕ → ℝ}
    (h : ∀ j ≤ jf, ∀ k < K, ∀ u ∈ Set.Icc (a k) (a (k + 1)), ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ Kj j) :
    BddAbove (vset P K jf E' a w) := by
  refine ⟨∑ j ∈ Finset.range (jf + 1), max (Kj j) 0, ?_⟩
  rintro v ⟨j, hj, k, hk, u, hu, rfl⟩
  refine (h j hj k hk u hu).trans ((le_max_left (Kj j) 0).trans ?_)
  exact Finset.single_le_sum (f := fun j => max (Kj j) 0) (fun i _ => le_max_right _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

end QD.M8Square
