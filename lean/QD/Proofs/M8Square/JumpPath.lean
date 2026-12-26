module

public import QD.Proofs.M8Square.GridEvents
public import QD.Proofs.M8Square.JumpValue
public import QD.Proofs.M8Square.JumpZero
public import QD.Proofs.M8Square.PhiBox

/-!
# Lemma 13.10, item (3) of "Left": the pathwise jump of `φ = b + C_f Q_f` at a grid point

proof of Lemma 13.10. At one sample and a time `t`, with the selected branches on both sides
(`stretchVal`): `|φ_j(t⁺) - φ_j(t⁻)| ≤ (2 + 4C_f)ℓ_in^{-900}(2ℓ_in^{24}n_obs³ + 8(2R)²#s ∑_{i ∈ s} b_i(t⁻) + b_j(t⁻) +
Q_j(t⁻))` with `s = [j, j_fin]` (`abs_jump_le`). Session-14 finding: no use of `RL s₀` as an event. If the right side of `t` is
reached and `t` is a correction time, `jump_at` (hypothesis `hJ`) applies, the left upper solutions coming from the clauses at
`t⁻` (`UnstoppedLeft`) and the right one from `hgr`; otherwise nothing is inserted at `t` (`IsCorrectionRule`), the two sides
agree and the jump is `0`.
-/

@[expose] public section

open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.BranchSel QD.Lib.M8ParamMk QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The mass `b` at the time `t`, input `H`, parameter `z_i`, with the selected branch. -/
noncomputable def selMass (c : Cond) (Λobs : Finset (Fin 3 → ℤ)) (E ℓ t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (i : ℕ) : ℝ :=
  M8.boxdataMass Λobs (shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ i)
    (branchSel (walkMatrix c Λ) t (M8.param E ℓ i) H))

/-- The damping term `Q_f` at the time `t`, input `H`, parameter `z_i`, with the selected branch. -/
noncomputable def selQf (c : Cond) (Λobs : Finset (Fin 3 → ℤ)) (E ℓ t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (i : ℕ) : ℝ :=
  M8.boxdataQf (heightLength (1 - t) (M8.eta ℓ i)) Λobs (shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ i)
    (branchSel (walkMatrix c Λ) t (M8.param E ℓ i) H))

lemma stretchVal_eq (c : Cond) (Λobs : Finset (Fin 3 → ℤ)) (Cf E ℓ : ℝ) (j : ℕ) {t : ℝ≥0}
    (ht : 0 < 1 - (t : ℝ) + M8.eta ℓ j) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ t H =
      selMass c Λobs E ℓ t H j + Cf * selQf c Λobs E ℓ t H j := by
  rw [stretchVal, ← param_eq_mk, phiV_twoRes Λobs _ Cf ht]
  rfl

/-- **The pathwise jump at a grid point** (see the module docstring). -/
theorem abs_jump_le {S : Matrix Λ Λ ℝ} {c : Cond} (hS : S = walkMatrix c Λ) {𝒬 : Matrix Λ Λ ℂ}
    {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ Cf nobs : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀)
    (hℓ : 1 ≤ ℓin) (hn : 0 ≤ nobs) (hR : 0 ≤ M8.radius ℓin) (hCf : 0 ≤ Cf) {t : ℝ≥0} {j : ℕ}
    (hj : j ≤ M8.jFin ℓ ℓin) (ht : 0 < 1 - (t : ℝ) + M8.eta ℓ j) (hη : ∀ i, 0 < M8.eta ℓ i)
    (hgr : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t →
      ∃ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g)
    (hJ : M8.IsCorrectionTime ℓ ℓin t → M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t →
      ∀ (gl : ℕ → Λ → ℂ) (gr : Λ → ℂ),
      (∀ i, i ≤ M8.jFin ℓ ℓin → IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ i) (gl i)) →
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) gr →
      |√(M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) gr)) -
          √(M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j)
            (gl j)))| ≤
        ℓin ^ (-1000 : ℝ) * (ℓin ^ 12 * nobs ^ (3 / 2 : ℝ) + 2 * (2 * M8.radius ℓin) * ∑ i ∈ Finset.Icc j (M8.jFin ℓ ℓin),
          √(M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ i)
            (gl i)))) ∧
      √(∑ x, ‖M8.boxdataQ₁ Λobs (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) gr) x -
          M8.boxdataQ₁ Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j)
            (gl j)) x‖ ^ 2) ≤
        ℓin ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) *
          (ℓin ^ 12 * nobs ^ (3 / 2 : ℝ) + 2 * (2 * M8.radius ℓin) * ∑ i ∈ Finset.Icc j (M8.jFin ℓ ℓin),
            √(M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ i)
              (gl i)))) ∧
      √(∑ x, ‖M8.boxdataQ₂ Λobs (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) gr) x -
          M8.boxdataQ₂ Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j)
            (gl j)) x‖ ^ 2) ≤
        ℓin ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) *
          (ℓin ^ 12 * nobs ^ (3 / 2 : ℝ) + 2 * (2 * M8.radius ℓin) * ∑ i ∈ Finset.Icc j (M8.jFin ℓ ℓin),
            √(M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ i)
              (gl i))))) :
    |stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ t (M8.comparisonPath ℓ ℓin Hhat Ytilde t) -
        stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ t
          (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t)| ≤
      (2 + 4 * Cf) * ℓin ^ (-900 : ℝ) * (2 * ℓin ^ 24 * nobs ^ 3 + 8 * (2 * M8.radius ℓin) ^ 2 *
        (Finset.Icc j (M8.jFin ℓ ℓin)).card *
          ∑ i ∈ Finset.Icc j (M8.jFin ℓ ℓin), selMass c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) i +
        selMass c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) j +
        selQf c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) j) := by
  subst hS
  rw [stretchVal_eq c Λobs Cf E ℓ j ht, stretchVal_eq c Λobs Cf E ℓ j ht]
  have hz : ∀ i, 0 < (M8.param E ℓ i).im := fun i => by rw [param_im]; exact hη i
  by_cases hjump : M8.IsCorrectionTime ℓ ℓin t ∧
      M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t
  · obtain ⟨hct, hRR⟩ := hjump
    have hgl : ∀ i, i ≤ M8.jFin ℓ ℓin → IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t
        (M8.param E ℓ i) (branchSel (walkMatrix c Λ) t (M8.param E ℓ i) (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t)) :=
      fun i hi => by
        obtain ⟨g, hg, -⟩ := hRR.2 i hi
        exact (upperSel_iff (hz i) _).2 ⟨g, Or.inl hg⟩
    have hgr' : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j)
        (branchSel (walkMatrix c Λ) t (M8.param E ℓ j) (M8.comparisonPath ℓ ℓin Hhat Ytilde t)) := by
      obtain ⟨g, hg⟩ := hgr hRR
      exact (upperSel_iff (hz j) _).2 ⟨g, Or.inl hg⟩
    obtain ⟨hb, hq₁, hq₂⟩ := hJ hct hRR _ _ hgl hgr'
    have hh : 0 < heightLength (1 - t) (M8.eta ℓ j) := Real.rpow_pos_of_pos (by linarith) _
    exact abs_jump_value_le Λobs _ _ hℓ hn (by positivity) hh hCf (Finset.Icc j (M8.jFin ℓ ℓin))
      (fun i => selMass c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) i)
      (fun i _ => boxdataMass_nonneg Λobs _) hb hq₁ hq₂
  · -- nothing is inserted at `t`: the two sides agree
    have e : M8.comparisonPath ℓ ℓin Hhat Ytilde t = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t :=
      comparisonPath_eq_left_of_zero fun hct => (hrule t hct).2 fun hRR => hjump ⟨hct, hRR⟩
    rw [e, sub_self, abs_zero]
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc j (M8.jFin ℓ ℓin), selMass c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) i :=
      Finset.sum_nonneg fun i _ => boxdataMass_nonneg Λobs _
    have h2 : 0 ≤ selMass c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) j := boxdataMass_nonneg Λobs _
    have h3 : 0 ≤ selQf c Λobs E ℓ t (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) j := zero_le_boxdataQf _ Λobs _
    have h4 : 0 ≤ ℓin ^ (-900 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hℓ) _
    have h5 : 0 ≤ ℓin := zero_le_one.trans hℓ
    have h6 : (0 : ℝ) ≤ (Finset.Icc j (M8.jFin ℓ ℓin)).card := Nat.cast_nonneg _
    have h7 : 0 ≤ 2 * ℓin ^ 24 * nobs ^ 3 := by positivity
    have h8 : 0 ≤ 8 * (2 * M8.radius ℓin) ^ 2 * ((Finset.Icc j (M8.jFin ℓ ℓin)).card : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg (by linarith) h4) (add_nonneg (add_nonneg (add_nonneg h7 (mul_nonneg h8 h1)) h2) h3)

end QD.M8Square
