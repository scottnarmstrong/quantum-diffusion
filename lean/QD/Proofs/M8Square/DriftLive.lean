module

public import QD.Proofs.M8Square.DriftState
public import QD.Proofs.M8Square.JumpAt
public import QD.Proofs.M8Square.WardSizes
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M3.M3Residual
public import QD.Statements.M4.M4InputsClaim
public import QD.Lib.PersistShared

/-!
# Lemma 13.10, Step 1: the drift bound at a live state from the inputs

`drift_live`: at a state with the bounds of the evolution (`M4.EvolutionCore` with `R = R(ℓ_in)`, `ε₂ = μ`), the basic bounds
against an initial resolvent and the fourth-power hypothesis with `υ`, the Itô drift of `b + C_f Q_f` (`driftV` of
`stretch_ito`, `a = 1 + η`) is at most `C_f · 32 (C_k √h T)²/h⁴ + (1 + 5C_f) β h² b` with `T = 2Rh² ∑_{y ∈ Λ_obs} Im g_y` and
`β = (4C_U R^151 + C_V R^154 + C_V R^8) υ ≤ 1/16`. The hypotheses of `drift_state_le` come from: `QD.Ward.Stmt` (`ward_at`,
`δ = (2Rh²)⁻¹`), `QD.M4InputsClaim.Stmt` (the reference `K⁺` with columns `≤ C_k √h`; `IsUnit`, `‖𝓘‖ + τ‖X⁺‖ ≤ C₀`),
`QD.M2Bracket.Stmt` at order zero (`γ = 1`), `QD.M4DriftClaim.Stmt` (`‖Υ‖ ≤ C_U R^150 υ`, with `M3.DisplacedHyp` at `q_max = 0`
from the Ward identity, `displacedHyp_zero`), `QD.M3Residual.Stmt` (the box clauses, `w₁ = w₂`, `up₁ = true`, `up₂ = false`).

**Names.** `drift_live`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

open QD.Lib.BranchRegularity QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖PₓG‖ ≤ 4R⁴h` from `‖PₓG‖² ≤ 2Rh² ‖Gₓₓ‖`, `‖Gₓₓ‖ ≤ R²`, `R ≥ 1`. -/
lemma le_four_of_sq {p R h B : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hh : 0 ≤ h) (hB : B ≤ R ^ 2)
    (hsq : p ^ 2 ≤ (2 * R * h ^ 2) * B) : p ≤ 4 * R ^ 4 * h := by
  have h0 : 0 ≤ 4 * R ^ 4 * h := by positivity
  refine (pow_le_pow_iff_left₀ hp h0 two_ne_zero).1 (hsq.trans ?_)
  have h1 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have h2 : 1 ≤ R ^ 5 := one_le_pow₀ hR
  have hR0 : 0 ≤ R := by linarith
  have e : (4 * R ^ 4 * h) ^ 2 = 16 * R ^ 5 * R ^ 3 * h ^ 2 := by ring
  rw [e]
  have h3 : 2 * R * h ^ 2 * B ≤ 2 * R ^ 3 * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * R * h ^ 2)
    nlinarith
  nlinarith [sq_nonneg h]

/-- A positive semidefinite `C₁A - S` stays so for a larger `C` when `S` is positive semidefinite. -/
lemma psd_enlarge {n : Type*} [Fintype n] {A S : Matrix n n ℂ} {C₁ C : ℝ} (h₁ : 0 < C₁) (hC : C₁ ≤ C)
    (hS : S.PosSemidef) (h : (((C₁ : ℝ) : ℂ) • A - S).PosSemidef) : (((C : ℝ) : ℂ) • A - S).PosSemidef := by
  have e : ((C : ℝ) : ℂ) • A - S = ((C / C₁ : ℝ) : ℂ) • (((C₁ : ℝ) : ℂ) • A - S) + ((C / C₁ - 1 : ℝ) : ℂ) • S := by
    have hne : (C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₁.ne'
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    ring
  have h1 : 0 ≤ C / C₁ := div_nonneg (h₁.le.trans hC) h₁.le
  have h2 : 0 ≤ C / C₁ - 1 := by rw [sub_nonneg, le_div_iff₀ h₁, one_mul]; exact hC
  rw [e]
  exact (h.smul (Complex.zero_le_real.2 h1)).add (hS.smul (Complex.zero_le_real.2 h2))

/-- **The drift bound of Step 1 at a live state, from the inputs** (see the module docstring). -/
theorem drift_live (hWard : QD.Ward.Stmt) (hBr : QD.M2Bracket.Stmt) (hDrift : QD.M4DriftClaim.Stmt)
    (hRes : QD.M3Residual.Stmt) (hInp : QD.M4InputsClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ Cf Ck CU CV L₀ ε₀ : ℝ, 0 < Cf ∧ 1 ≤ Cf ∧ 0 < Ck ∧ 0 < CU ∧ 0 < CV ∧ 2 ≤ L₀ ∧ 0 < ε₀ ∧
    ∀ ℓin : ℝ, L₀ ≤ ℓin → ∀ μ : ℝ, 0 < μ → μ ≤ ε₀ → μ ≤ 1 / 16 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ E' η : ℝ, E' ∈ Set.Icc a b → 0 < η → η ≤ 1 →
    ∀ s₀ sF u : ℝ, 1 / 2 ≤ s₀ → s₀ < sF → sF < 1 → s₀ ≤ u → u ≤ sF →
    ∀ qpol qstar qmax : ℕ, 1 ≤ qpol → ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ) →
      1 ≤ qstar → qstar ≤ qmax →
    ∀ (H₀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → A.IsHermitian →
      M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀ → IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g →
    M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n (M8.radius ℓin) μ
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) g →
    M4.BasicBounds n ℓin (M8.radius ℓin) (heightLength (1 - u) η)
      (shiftedResolvent H₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) →
    ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      M3.FourthPowerHyp υ (heightLength (1 - u) η) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) →
      (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ ≤ 1 / 16 →
    ∀ Λobs : Finset (Fin 3 → ℤ),
      driftV (QD.indicator Λobs) Cf (1 + η) u
          (Matrix.of.symm (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ))
          (Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ Finset.univ))
          (fun ι => Matrix.of.symm (pairNoise (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ ι)) ≤
        Cf * (32 * (Ck * √(heightLength (1 - u) η) * ((2 * M8.radius ℓin * heightLength (1 - u) η ^ 2) *
          ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs),
            (siteTrace (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) y).im)) ^ 2 /
            heightLength (1 - u) η ^ 4) +
        (1 + 5 * Cf) * ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ) *
          heightLength (1 - u) η ^ 2 * M8.boxdataMass Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) := by
  obtain ⟨Ck, C₀, ε₁, hCk, hC₀, hε₁, hI⟩ := hInp cstar hc0 hc1 a b ha hab hb
  obtain ⟨Cf₁, hCf₁, hB⟩ := hBr C₀ hC₀
  obtain ⟨CU, L₁, ε₂, hCU, hL₁, hε₂, hD⟩ := hDrift cstar hc0 hc1 a b ha hab hb
  obtain ⟨Cq', -, hD'⟩ := hD 8 (by norm_num)
  obtain ⟨CV, Cr, L₂, ε₃, hCV, -, hL₂, hε₃, hR⟩ := hRes a b ha hab hb cstar hc0 hc1
  refine ⟨max Cf₁ 1, Ck, CU, CV, max L₁ L₂, min ε₁ (min ε₂ ε₃), hCf₁.trans_le (le_max_left _ _), le_max_right _ _, hCk,
    hCU, hCV, hL₁.trans (le_max_left _ _), lt_min hε₁ (lt_min hε₂ hε₃), ?_⟩
  set Cf := max Cf₁ 1 with hCfdef
  have hCf : 0 < Cf := hCf₁.trans_le (le_max_left _ _)
  intro ℓin hL μ hμ hμε hμ16 n Λ hcube c hc hdeg M hM E' η hE hη hη1 s₀ sF u hs₀ hsF hsF1 hu0 hu1 qpol qstar qmax
    hqpol hpow hq1 hq2 H₀ A g₀ g hH₀ hA hg₀ hg hev hbb υ hυ hυ1 hfour hβ Λobs
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hL2 : 2 ≤ ℓin := hL₁.trans ((le_max_left _ _).trans hL)
  have hR1 : 1 ≤ M8.radius ℓin := Real.one_le_rpow (by linarith) (by norm_num)
  have hpos : 0 < 1 - u + η := by linarith
  have hh0 : 0 < heightLength (1 - u) η := QD.Lib.Moment.heightLength_pos (by linarith)
  have hu0' : 0 ≤ u := by linarith
  have hu1' : u ≤ 1 := by linarith
  have hg₀' : IsUpperSolution H₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀ := by
    rcases hg₀ with h' | ⟨h0, -⟩
    · exact h'
    · exact absurd h0 hη.ne'
  obtain ⟨hw₁, hw₂, hDδ⟩ := ward_at hWard hc0 hc1 ha hab hb hcube hc hdeg hM hE hη.le hη1 hL2 hs₀ hsF hsF1 hu0 hu1
    hH₀ hA hg₀' hg hqpol hpow hq1 hq2 hbb
  have hδ : 0 < (2 * M8.radius ℓin * heightLength (1 - u) η ^ 2)⁻¹ := by positivity
  obtain ⟨hev1, hev2, hev3, hev4, hevn, hev6⟩ := hev
  -- the reference, `IsUnit` and `‖𝓘‖ + τ‖X⁺‖ ≤ C₀` (`QD.M4InputsClaim.Stmt`)
  have hI' := hI n Λ hcube c hc hdeg M hM u hu0' hu1' E' η hE hη.le hη1 hpos
  simp only [hη, ↓reduceIte] at hI'
  obtain ⟨hcol, -, hgap⟩ := hI'
  have hcolK := fun y => (hcol hevn y).1
  have hrowK := fun y => (hcol hevn y).2
  obtain ⟨hunit, hC0b, -⟩ := hgap A g hA (Or.inl hg) μ hμ (hμε.trans (min_le_left _ _)) hev3 hev4
  have hn : 1 ≤ n := by
    by_contra hn0
    have e : n = 0 := by omega
    rw [e, Nat.cast_zero] at hevn
    linarith
  -- the bracket at order zero (`QD.M2Bracket.Stmt`, `γ = 1`)
  have hbr := (hB cstar hc0 hc1 n Λ hn hcube c hc hdeg M hM u _ hu0' hu1' hunit hC0b).1 (fun _ => 1)
    ⟨fun _ => one_pos, rfl⟩ 0 Finset.univ
  dsimp only at hbr
  have hbr' : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((Cf : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
        ∑ ι, modDirection (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (direction (walkMatrix c Λ) ι) * Z *
          (modDirection (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (direction (walkMatrix c Λ) ι))ᴴ).PosSemidef := fun Z hZ => by
    have h1 := (hbr.1 Z hZ).1
    have e : ∀ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ => (1 : ℝ)) 0 Y = Y :=
      QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero rfl
    have h1' : (((Cf₁ : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
        ∑ ι, modDirection (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (direction (walkMatrix c Λ) ι) * Z *
          (modDirection (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (direction (walkMatrix c Λ) ι))ᴴ).PosSemidef := by
      simpa only [one_pow, inv_one, mul_one, e] using h1
    exact psd_enlarge hCf₁ (le_max_left _ _) (Matrix.posSemidef_sum _ fun ι _ => hZ.mul_mul_conjTranspose_same _) h1'
  -- `‖Υ(G)‖, ‖Υ(G^*)‖ ≤ C_U R^150 υ` (`QD.M4DriftClaim.Stmt`, `M3.DisplacedHyp` at order zero)
  have hGn := norm_le_of_ward hδ hDδ hw₂
  rw [inv_inv] at hGn
  have hdisp : M3.DisplacedHyp 8 (M8.radius ℓin) 1 υ (heightLength (1 - u) η) (fun _ => 1) 0
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) := by
    refine displacedHyp_zero (by norm_num) hυ1 ?_ fun x => ?_
    · refine hGn.trans ?_
      have h1 : M8.radius ℓin ≤ M8.radius ℓin ^ 4 := le_self_pow₀ hR1 (by norm_num)
      have h2 : 0 ≤ heightLength (1 - u) η ^ 2 := sq_nonneg _
      nlinarith
    · have hblk : ‖block (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) x x‖ ≤ M8.radius ℓin ^ 2 := by
        rw [← matOpNorm_eq_norm]
        exact hev1 x x
      have h1 := sq_norm_siteProj_mul_le hδ hDδ hw₂ x
      have h2 := sq_norm_mul_siteProj_le hδ hDδ hw₁ x
      rw [inv_inv] at h1 h2
      have h3 := le_four_of_sq (norm_nonneg _) hR1 hh0.le hblk h1
      have h4 := le_four_of_sq (norm_nonneg _) hR1 hh0.le hblk h2
      linarith
  have hDc := hD' (1 / 10 ^ 16) (by positivity) le_rfl ℓin ((le_max_left _ _).trans hL) μ hμ
    (hμε.trans ((min_le_right _ _).trans (min_le_left _ _))) n Λ hcube c hc hdeg M hM E' η hE hη.le hη1 s₀ u hs₀ hu0
    hu1' (fun h => absurd h hη.ne') H₀ A g₀ g hH₀ hA hg₀ (Or.inl hg) υ hυ hυ1
  simp only [hη, ↓reduceIte, lengthR_tenPow16_eq_radius] at hDc
  have hU := hDc hbb hev1 hev2 hev3 hev4 1 (fun _ => 1) 0 hdisp hfour
  have hU₁ := (hU _ (Set.mem_insert _ _)).2.1
  have hU₂ := (hU _ (Set.mem_insert_of_mem _ rfl)).2.1
  rw [matOpNorm_eq_norm] at hU₁ hU₂
  -- the box clauses (`QD.M3Residual.Stmt`)
  have hRc := hR (1 / 10 ^ 16) (by positivity) le_rfl ℓin ((le_max_right _ _).trans hL) μ hμ
    (hμε.trans ((min_le_right _ _).trans (min_le_right _ _))) n Λ hcube c hc hdeg M hM A hA u hu0' hu1' E' E' η hE hE
    hη.le hη1 true false (fun h => absurd h (by decide)) (fun _ => g) υ hυ hυ1
  simp only [hη, ↓reduceIte, lengthR_tenPow16_eq_radius, Bool.false_eq_true] at hRc
  have hmem : ∀ w ∈ ({⟨E', η⟩, ⟨E', η⟩} : Set ℂ), w = ⟨E', η⟩ := by
    intro w hw
    rcases hw with hw | hw
    · exact hw
    · exact hw
  have hbox := (hRc (fun w hw => by rw [hmem w hw]; exact Or.inl hg) (fun w hw => by
    rw [hmem w hw]
    exact ⟨hfour, hbb.1, hbb.2.1, hev1, hev2, hev3, hev4⟩)).2.2 trivial trivial trivial Λobs
  have hres0 := hbox.1 Finset.univ
  have hnoise0 := hbox.2 Finset.univ
  -- the drift bound at one state
  set R := M8.radius ℓin with hRdef
  set h := heightLength (1 - u) η with hhdef
  set β := (4 * CU * R ^ 151 + CV * R ^ 154 + CV * R ^ 8) * υ with hβdef
  have hR0 : 0 ≤ R := by linarith
  have hβ0 : 0 ≤ β := by positivity
  have hb1 : CV * R ^ 154 * υ ≤ β := by
    have : 0 ≤ (4 * CU * R ^ 151 + CV * R ^ 8) * υ := by positivity
    linarith [show β = CV * R ^ 154 * υ + (4 * CU * R ^ 151 + CV * R ^ 8) * υ by ring]
  have hb2 : CV * R ^ 8 * υ ≤ β := by
    have : 0 ≤ (4 * CU * R ^ 151 + CV * R ^ 154) * υ := by positivity
    linarith [show β = CV * R ^ 8 * υ + (4 * CU * R ^ 151 + CV * R ^ 154) * υ by ring]
  have hUβ : 2 * (CU * R ^ 150 * υ) * (2 * R * h ^ 2)⁻¹⁻¹ ≤ β * h ^ 2 := by
    rw [inv_inv]
    have : 0 ≤ (CV * R ^ 154 + CV * R ^ 8) * υ * h ^ 2 := by positivity
    linarith [show β * h ^ 2 = 2 * (CU * R ^ 150 * υ) * (2 * R * h ^ 2) + (CV * R ^ 154 + CV * R ^ 8) * υ * h ^ 2 by
      ring]
  have hQ0 : 0 ≤ M8.boxdataQf h Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) := by
    unfold M8.boxdataQf M3.boxQ M3.euclidNormSq
    positivity
  have hbQ := add_nonneg (boxdataMass_nonneg Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)) hQ0
  have hres : √(M3.euclidNormSq (M3.residualDrift (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ Finset.univ *ᵥ QD.indicator Λobs)) +
      √(M3.euclidNormSq ((M3.residualDrift (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ Finset.univ)ᵀ *ᵥ QD.indicator Λobs)) ≤
      β * h ^ 3 * √(M8.boxdataMass Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) +
        M8.boxdataQf h Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)) :=
    hres0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 (by positivity)) (Real.sqrt_nonneg _))
  have hnoise : ∑ ι, (M3.euclidNormSq (pairNoise (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ ι *ᵥ QD.indicator Λobs) +
      M3.euclidNormSq ((pairNoise (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ ι)ᵀ *ᵥ QD.indicator Λobs)) ≤
      β * h ^ 4 * (M8.boxdataMass Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) +
        M8.boxdataQf h Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)) :=
    hnoise0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 (by positivity)) hbQ)
  have hXK : ‖twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ -
      walkKernel (walkMatrix c Λ) u (scStieltjes ⟨E', η⟩) (starRingEnd ℂ (scStieltjes ⟨E', η⟩))‖ ≤ μ * h ^ 2 := by
    rw [← matOpNorm_eq_norm]
    exact hev6
  have has : 1 + η - u = (h ^ 2)⁻¹ := by
    rw [hhdef, QD.Lib.PersistShared.heightLength_sq hpos, inv_inv]
    ring
  have key := drift_state_le c hc' hdeg Λobs hδ hDδ hw₁ hw₂ hXK (by positivity) hcolK hrowK hh0 has hμ16 hβ0 hβ
    hCf.le hbr' hU₁ hU₂ hUβ hres hnoise
  rw [inv_inv] at key
  exact key

end QD.M8Square
