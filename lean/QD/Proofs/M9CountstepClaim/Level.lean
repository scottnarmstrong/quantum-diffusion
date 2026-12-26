module

public import QD.Proofs.M9CountstepClaim.Cases
public import QD.Proofs.M9CountstepClaim.Asymp
public import QD.Proofs.M9CountstepClaim.Geometry
public import QD.Lib.BulkInterval
public import QD.Lib.CubeLaw
public import QD.Lib.Walk

/-!
# `M9CountstepClaim` at one level: the two cases with the inputs instantiated (proof of Proposition 14.1)

The events of the three inputs at the given level, cube and energy, and the two cases of the proof: the first case
(`M ≤ Θ^{10^{-25}}`, the prescribed sites `x₀ + tσ e₂`, Proposition 13.3 with Lemma 14.5 and Lemma 14.8) and the second case
(Lemma 14.8 at `x₀`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal ENNReal

namespace QD.M9CountstepClaim

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The event where Lemma 14.8 fails on the box `Q` (side `n_obs`). -/
def transFail (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (J E L ε ctr Ctr Cdiag Θ : ℝ)
    (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) : Set Ω :=
  {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
    ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent ((((Real.sqrt (timeOf J))⁻¹ : ℝ) : ℂ) •
      hermitianBM S W (timeOf J).toNNReal ω) (normalizedShift J E)) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q -
      Y).PosSemidef ∧
    ctr / 2 * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re ∧
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3 ∧
    ((Y * Y).trace).re ≤ L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5 ∧
    (¬ M8.IsSmallOrbitalCase M Θ → M8.BoxDiagBound Cdiag Q Y)}

/-- The hypothesis of Proposition 13.3 on the cells of `Λ'`. -/
def CellsHyp (P : Measure Ω) (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (cdens cloc E Θ : ℝ)
    (corner ε : Fin 3 → ℤ) : Prop :=
  ∀ m m' : Fin 3 → ℕ, (∀ i, m i < ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) →
    (∀ i, m' i < ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) → M8.CellsAdjacent m m' →
    P {ω | ¬ M8.IsGoodPair cdens cloc E (M8.cellSide Θ) Λ (M8.countCell corner ε Θ m) (M8.countCell corner ε Θ m')
      (hermitianBM S W 1 ω)} ≤ ENNReal.ofReal (Θ ^ (-10 : ℝ))

/-- The event bounded by Proposition 13.3. -/
def countFail (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ctr Ctr Θ E η θ : ℝ) (Λ' : Finset (Fin 3 → ℤ))
    (q : ℕ) (𝒜 : Finset (Fin 3 → ℤ)) : Set Ω :=
  {ω | M8.StartEstimate ctr Ctr Θ E η Λ' (hermitianBM S W 1 ω) ∧
    ¬ ∃ V : Matrix (Λ × Fin M) (Fin q) ℂ, orbProjSet M 𝒜 * V = V ∧ Vᴴ * V = 1 ∧
      Matrix.PosSemidef (Vᴴ * matImPart (matResolvent (hermitianBM S W 1 ω) ((E : ℂ) + Complex.I * (η : ℂ))) * V -
        (θ : ℂ) • 1)}

/-- The count on the set `A` of sites. -/
def CountOn (J E ν : ℝ) (k : ℕ) (A : Finset Λ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  k * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E H')) (orbitalsOf M A)) (J ^ (-ν))

/-- The shifted energy of Proposition 13.3 lies in `[-b', b']`. -/
lemma energy_window {E J A δ b' r Cbulk bulk re : ℝ} (hCb : 0 ≤ Cbulk) (hJ2 : 0 < J ^ (-2 : ℝ)) (hJ34 : J ^ (-2 : ℝ) < 1)
    (hE : |E| ≤ 1 + A / 2 + bulk) (hbulk : bulk ≤ Cbulk * (2 * r)) (hr0 : 0 ≤ r) (hr : r ≤ δ / (8 * (Cbulk + 1)))
    (hen : 1 + A / 2 + δ / 4 + J ^ (-2 : ℝ) ≤ b' * (1 - J ^ (-2 : ℝ)))
    (hre : |re| ≤ (|E| + J ^ (-2 : ℝ)) / √(1 - J ^ (-2 : ℝ))) : re ∈ Set.Icc (-b') b' := by
  have h8 : 0 < 8 * (Cbulk + 1) := by positivity
  rw [le_div_iff₀ h8] at hr
  have hbe : Cbulk * (2 * r) ≤ δ / 4 := by nlinarith
  set s := 1 - J ^ (-2 : ℝ) with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsq0 : 0 < √s := Real.sqrt_pos.2 hs0
  have hsq_s : s ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hnum : 0 ≤ |E| + J ^ (-2 : ℝ) := by positivity
  have h1 : (|E| + J ^ (-2 : ℝ)) / √s ≤ b' := by
    rw [div_le_iff₀ hsq0]
    have : |E| + J ^ (-2 : ℝ) ≤ b' * s := by linarith
    have hb' : 0 ≤ b' := by
      by_contra h
      push Not at h
      nlinarith [abs_nonneg E]
    nlinarith
  exact abs_le.1 (hre.trans h1)

/-- `η = Im z_*/√s_J` is in the range of Proposition 13.3:
`J^{-10} = e^{-10Θ/C_cnt} ≤ η ≤ 4J^{-2} ≤ Θ^{-2}`. -/
lemma eta_range {J Θ η Ccnt : ℝ} (hΘ : Θ = countTheta Ccnt J) (hC : 0 < Ccnt) (hJ : 1 ≤ J) (hM : (M : ℝ) ≤ Θ ^ (0.001 : ℝ))
    (heta : 4 * J ^ (-2 : ℝ) ≤ Θ ^ (-2 : ℝ)) (hJ34 : J ^ (-2 : ℝ) ≤ 3 / 4) (hlow : J ^ (-10 : ℝ) ≤ η)
    (hup : η ≤ (J ^ (-10 : ℝ) + J ^ (-2 : ℝ)) / √(1 - J ^ (-2 : ℝ))) : M8.InCountRange M Θ (10 / Ccnt) η := by
  have hJ0 : 0 < J := by linarith
  refine ⟨hM, ?_, ?_⟩
  · rw [hΘ, exp_theta hC.ne' hJ0]
    exact hlow
  · refine hup.trans ?_
    have hs0 : 0 < 1 - J ^ (-2 : ℝ) := by linarith
    have hsq0 : 0 < √(1 - J ^ (-2 : ℝ)) := Real.sqrt_pos.2 hs0
    have hsq2 : 1 / 2 ≤ √(1 - J ^ (-2 : ℝ)) := Real.le_sqrt_of_sq_le (by linarith)
    have hJ10 : J ^ (-10 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
    rw [div_le_iff₀ hsq0]
    have h4 : 4 * J ^ (-2 : ℝ) * (1 / 2) ≤ Θ ^ (-2 : ℝ) * √(1 - J ^ (-2 : ℝ)) :=
      mul_le_mul heta hsq2 (by norm_num) (le_trans (by positivity) heta)
    linarith

/-- **First case** (proof of Proposition 14.1): the count on the prescribed sites `x₀ + tσ e₂` fails with
probability at most
`J^{-D₁}`. -/
lemma small_key {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {n : ℕ} {a0 : Fin 3 → ℤ} (hΛeq : Λ = cube a0 n) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0)
    {J E Θ Ccnt cbox ctr Ctr Cdiag Cp ν D₁ b' cdens cloc : ℝ} {k : ℕ} {x₀ : Fin 3 → ℤ} {σ : ℤ}
    (hΘ : Θ = countTheta Ccnt J) (hCc0 : 0 < Ccnt) (hJ1 : 1 < J) (hΘ4 : 4 ≤ Θ) (hM1 : 1 ≤ M) (hctr : 0 < ctr)
    (hsmall : M8.IsSmallOrbitalCase M Θ) (hσ : σ = 1 ∨ σ = -1)
    (hline : ∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ) (hfitn : 2 * Θ ^ (1.05 : ℝ) + k ≤ n)
    (heta : 4 * J ^ (-2 : ℝ) ≤ Θ ^ (-2 : ℝ)) (hJ34 : J ^ (-2 : ℝ) ≤ 3 / 4)
    (hEs : (normalizedShift J E).re ∈ Set.Icc (-b') b')
    (hcells : (M : ℝ) ≤ Θ ^ (0.001 : ℝ) → ∀ c₀ ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube c₀ ε Θ ⊆ Λ →
      CellsHyp P S W cdens cloc (normalizedShift J E).re Θ c₀ ε)
    (hcount : ∀ η, M8.InCountRange M Θ (10 / Ccnt) η → ∀ E' ∈ Set.Icc (-b') b', ∀ corner ε : Fin 3 → ℤ,
      (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube corner ε Θ ⊆ Λ → CellsHyp P S W cdens cloc E' Θ corner ε →
      ∀ 𝒜, M8.IsPrescribedSites corner ε (100 * (k + 2) ^ 2 + 1) k 𝒜 →
      P (countFail S W (ctr / 2) (max Ctr 1) Θ E' η (Real.exp (-(ν / Ccnt * Θ))) (M8.countCube corner ε Θ) (k * M) 𝒜) ≤
        ENNReal.ofReal (Real.exp (-((D₁ + 1) / Ccnt * Θ))))
    (htrans : ∀ x σ' : Fin 3 → ℤ, x ∈ Λ → (∀ i, σ' i = 1 ∨ σ' i = -1) →
      M8.orientedBox x σ' 0 (M8.nObs M Θ cbox) ⊆ Λ →
      P (transFail S W J E (M8.ellIn M Θ) (ctr / 200) ctr Ctr Cdiag Θ (M8.nObs M Θ cbox)
        (M8.orientedBox x σ' 0 (M8.nObs M Θ cbox))) ≤ ENNReal.ofReal (Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ)))
    (hfin : Real.exp (-((D₁ + 1) / Ccnt * Θ)) + |Cp| * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ J ^ (-D₁)) :
    P {ω | ¬ CountOn J E ν k (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1)
      (hermitianBM S W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (J ^ (-D₁)) := by
  have hJ0 : 0 < J := by linarith
  have hΘ1 : 1 ≤ Θ := by linarith
  have hJ2' : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hsdef : timeOf J = 1 - J ^ (-2 : ℝ) := rfl
  have hs : 0 < timeOf J := by rw [hsdef]; linarith
  have hs1 : timeOf J ≤ 1 := by rw [hsdef]; linarith
  have hsqrt0 : 0 < √(timeOf J) := Real.sqrt_pos.2 hs
  have hc1' : 1 ≤ (√(timeOf J))⁻¹ := one_le_inv_iff₀.2 ⟨hsqrt0, Real.sqrt_le_one.mpr hs1⟩
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0001 : (M : ℝ) ≤ Θ ^ (0.001 : ℝ) :=
    hsmall.trans (Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num))
  obtain ⟨hcsL, hcs1, hcsU⟩ := countCubeSide_ge hΘ4
  set m := M8.countCubeSide Θ with hmdef
  have hn2m : 2 * m + k ≤ n := by
    have h1 : (2 * m + k : ℝ) ≤ n := by linarith
    exact_mod_cast h1
  obtain ⟨corner, εd, hεd, hsub, hbox⟩ :=
    exists_count_corner hσ (hsites := fun t ht => hΛeq ▸ hline t ht) hn2m
  have hsubΛ : M8.countCube corner εd Θ ⊆ Λ := by rw [hΛeq]; exact hsub
  have hkw : k + 1 ≤ 100 * (k + 2) ^ 2 + 1 := by
    have h : k ≤ (k + 2) ^ 2 := by
      rw [sq]; exact le_trans (Nat.le_add_right k 2) (Nat.le_mul_of_pos_right _ (by omega))
    generalize (k + 2) ^ 2 = X at h ⊢
    omega
  have hpres := isPrescribed_line (w₀ := 100 * (k + 2) ^ 2 + 1) hσ hkw hbox
  set 𝒜 := (Finset.range (k + 1)).image fun t : ℕ => x₀ + ((t : ℤ) * σ) • (Pi.single 1 1 : Fin 3 → ℤ) with h𝒜
  have hA : ∀ x : Λ, x.1 ∈ 𝒜 →
      x ∈ Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1 := by
    intro x hx
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, t, by have := Finset.mem_range.1 ht; omega, he.symm⟩
  obtain ⟨hηlow, hηup, -⟩ := normalizedShift_bounds hJ0 hs hs1 E
  have hη : M8.InCountRange M Θ (10 / Ccnt) (normalizedShift J E).im :=
    eta_range hΘ hCc0 hJ1.le hM0001 heta hJ34 hηlow hηup
  have hcnt := hcount (normalizedShift J E).im hη (normalizedShift J E).re hEs corner εd hεd hsubΛ
    (hcells hM0001 corner εd hεd hsubΛ) 𝒜 hpres
  have hnobs : M8.nObs M Θ cbox = m := by simp only [M8.nObs, hsmall, ↓reduceIte]; rfl
  have hell : M8.ellIn M Θ = Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) := by simp only [M8.ellIn, hsmall, ↓reduceIte]
  have hQQ : M8.orientedBox corner εd 0 (M8.nObs M Θ cbox) = M8.countCube corner εd Θ := by
    rw [hnobs]; rfl
  have hQsub : M8.orientedBox corner εd 0 (M8.nObs M Θ cbox) ⊆ Λ := by rw [hQQ]; exact hsubΛ
  have hcorner : corner ∈ Λ := hsubΛ (corner_mem_orientedBox corner εd hcs1)
  have htr := htrans corner εd hcorner hεd hQsub
  have hcard : ((M8.countCube corner εd Θ).card : ℝ) = (m : ℝ) ^ 3 := by
    rw [M8.countCube, QD.Lib.OrientedBoxCard.card_orientedBox (dir_ne_zero hεd)]; push_cast; rfl
  have hL1 : 1 ≤ M8.ellIn M Θ := by rw [hell]; exact Real.one_le_rpow hΘ1 (by positivity)
  have hLΘ : M8.ellIn M Θ ≤ Θ := by
    rw [hell]
    calc Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) ≤ Θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
      _ = Θ := Real.rpow_one Θ
  have hR : M8.ellIn M Θ ^ (100 : ℝ) * M * (M8.nObs M Θ cbox : ℝ) ^ 5 ≤
      max Ctr 1 * ((M : ℝ) * (M8.countCube corner εd Θ).card) ^ 2 * Θ ^ (-(1 / 2 : ℝ)) := by
    rw [hcard, hnobs, hell]
    exact small_R_bound (by linarith) hcsL (by positivity) hM1r (le_max_right _ _)
  have hc₁ : ctr / 2 * M * ((M8.countCube corner εd Θ).card : ℝ) ≤ ctr / 2 * M * (M8.nObs M Θ cbox : ℝ) ^ 3 := by
    rw [hcard, hnobs]
  have hc₂ : Ctr * (M : ℝ) ^ 2 * (M8.nObs M Θ cbox : ℝ) ^ 3 ≤
      max Ctr 1 * (M : ℝ) ^ 2 * (M8.countCube corner εd Θ).card := by
    rw [hcard, hnobs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  have hthr : J ^ (-ν) ≤ (√(timeOf J))⁻¹ * Real.exp (-(ν / Ccnt * Θ)) := by
    rw [hΘ, exp_theta hCc0.ne' hJ0]
    exact le_mul_of_one_le_left (by positivity) hc1'
  have hmain := small_clause hW S hsymm hfar hJ0 hs (q := k * M)
    (Pr := fun Y => ¬ M8.IsSmallOrbitalCase M Θ → M8.BoxDiagBound Cdiag (M8.orientedBox corner εd 0 (M8.nObs M Θ cbox)) Y)
    hA hQQ hL1 hLΘ (by positivity : (0 : ℝ) ≤ ctr / 200)
    (by linarith : ctr / 200 ≤ ctr / 2 / 100) hc₁ hc₂ hR hthr hcnt htr
  have hlogΘ : 0 ≤ 1 + Real.log Θ := by have := Real.log_nonneg hΘ1; linarith
  have hCpy : Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ |Cp| * (1 + Real.log Θ) * Real.exp (-2 * Θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cp) hlogΘ) (Real.exp_pos _).le
  exact hmain.trans (final_prob (Real.exp_pos _).le hCpy (by positivity) hfin)

/-- **Second case** (proof of Proposition 14.1): `N` sites within the radius with the count, except on the
event where
Lemma 14.8 fails at `x₀`. -/
lemma large_clause {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {n : ℕ} {a0 : Fin 3 → ℤ}
    (hΛeq : Λ = cube a0 n) (S : Matrix Λ Λ ℝ) {J E Θ Ccnt cbox cRad ctr Ctr Cdiag Cp ν D₁ : ℝ} {k N NS : ℕ}
    {x₀ : Fin 3 → ℤ} (hΘ : Θ = countTheta Ccnt J) (hcbox : 0 < cbox) (hcR : cbox * Ccnt ≤ cRad)
    (hJ1 : 1 < J) (hΘ1 : 1 ≤ Θ) (hM1 : 1 ≤ M) (hctr : 0 < ctr) (hk : 1 ≤ k)
    (hsmall : ¬ M8.IsSmallOrbitalCase M Θ) (hx₀ : x₀ ∈ Λ) (hN2 : 2 ≤ N)
    (hNk : 16 * (k : ℝ) * (Cdiag ^ 2 + 1) ≤ N * (ctr / 2) ^ 2) (hNS : N ≤ NS)
    (hnobsM : (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) *
        (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ) * 100) +
        (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) ≤
      cbox * Θ / Real.log (Real.exp 1 * M) - 1)
    (hfit : 2 * |cbox| * Θ ≤ n) (hthrM : J ^ (-ν) ≤ ctr / 32 / (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)))
    (htrans : ∀ x σ' : Fin 3 → ℤ, x ∈ Λ → (∀ i, σ' i = 1 ∨ σ' i = -1) →
      M8.orientedBox x σ' 0 (M8.nObs M Θ cbox) ⊆ Λ →
      P (transFail S W J E (M8.ellIn M Θ) (ctr / 200) ctr Ctr Cdiag Θ (M8.nObs M Θ cbox)
        (M8.orientedBox x σ' 0 (M8.nObs M Θ cbox))) ≤ ENNReal.ofReal (Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ)))
    (hfinL : Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ J ^ (-D₁)) :
    P {ω | ¬ ∃ A : Finset Λ, A.Nonempty ∧ A.card ≤ NS ∧ (∀ x ∈ A, supDist x₀ x.1 ≤ countRadius cRad J M) ∧
      CountOn J E ν k A (hermitianBM S W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (J ^ (-D₁)) := by
  have hJ0 : 0 < J := by linarith
  have hJ2' : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hsdef : timeOf J = 1 - J ^ (-2 : ℝ) := rfl
  have hJ2lt : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hJ1 (by norm_num)
  have hs : 0 < timeOf J := by rw [hsdef]; linarith
  have hs1 : timeOf J ≤ 1 := by rw [hsdef]; linarith
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set nb := M8.nObs M Θ cbox with hnbdef
  have hnb' : nb = ⌊cbox * Θ / Real.log (Real.exp 1 * M)⌋₊ := by
    rw [hnbdef]; simp only [M8.nObs, hsmall, ↓reduceIte]
  have hell : M8.ellIn M Θ = (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)) := by simp only [M8.ellIn, hsmall, ↓reduceIte]
  have hl : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hl1 : 1 ≤ Real.log (Real.exp 1 * M) := by rw [hl]; have := Real.log_nonneg hM1r; linarith
  have hlpos : 0 < Real.log (Real.exp 1 * M) := by linarith
  have hKnb := (lt_of_le_of_lt hnobsM (Nat.sub_one_lt_floor (cbox * Θ / Real.log (Real.exp 1 * M)))).le
  rw [← hnb'] at hKnb
  have h2nb : 2 * nb ≤ n := by
    have hnbup : (nb : ℝ) ≤ cbox * Θ / Real.log (Real.exp 1 * M) := by
      rw [hnb']; exact Nat.floor_le (div_nonneg (by positivity) hlpos.le)
    have h1 : cbox * Θ / Real.log (Real.exp 1 * M) ≤ |cbox| * Θ := by
      rw [div_le_iff₀ hlpos]
      have h3 : cbox * Θ ≤ |cbox| * Θ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h4 : 0 ≤ |cbox| * Θ := by positivity
      nlinarith
    have h2 : (2 * nb : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  have hx₀' : x₀ ∈ cube a0 n := hΛeq ▸ hx₀
  obtain ⟨σv, hσv, hQsub⟩ := exists_box_in_cube hx₀' h2nb
  have hQsubΛ : M8.orientedBox x₀ σv 0 nb ⊆ Λ := by rw [hΛeq]; exact hQsub
  have htr := htrans x₀ σv hx₀ hσv hQsubΛ
  have hLp : M8.ellIn M Θ ^ (100 : ℝ) = (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ) * 100) := by
    rw [hell, ← Real.rpow_mul (by positivity)]
  have hLp1 : 1 ≤ M8.ellIn M Θ ^ (100 : ℝ) := by rw [hLp]; exact Real.one_le_rpow hM1r (by positivity)
  obtain ⟨hs0, hs2, hRb⟩ := large_params (a := ctr / 2) (C := max Ctr 1) (N := N) (nb := nb)
    (Lp := M8.ellIn M Θ ^ (100 : ℝ)) (Mr := M) (by positivity) (lt_of_lt_of_le one_pos (le_max_right _ _))
    (by positivity) (by positivity) hLp1 (by rw [hLp]; exact hKnb)
  have hQc : ((Finset.univ : Finset Λ).filter fun x => x.1 ∈ M8.orientedBox x₀ σv 0 nb).card ≤ nb ^ 3 := by
    rw [← QD.Lib.OrientedBoxCard.card_orientedBox (dir_ne_zero hσv) 0 nb]
    exact Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x _ y _ h => Subtype.ext h)
  have hradQ : ∀ x ∈ M8.orientedBox x₀ σv 0 nb, supDist x₀ x ≤ countRadius cRad J M := by
    intro x hx
    refine (supDist_le_of_mem_orientedBox hσv hx).trans ?_
    rw [hnb']
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hlpos.le)
    have hlogJ0 : 0 ≤ Real.log J := Real.log_nonneg hJ1.le
    rw [hΘ]
    unfold countTheta
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcR hlogJ0
  have hthr : J ^ (-ν) ≤ ctr / 2 / 16 / M8.ellIn M Θ := by
    rw [hell, show ctr / 2 / 16 = ctr / 32 by ring]
    exact hthrM
  have hLpos : 0 < M8.ellIn M Θ := by rw [hell]; positivity
  refine le_trans (measure_mono fun ω hω => ?_) (le_trans htr ?_)
  · rw [transFail, Set.mem_ofPred_eq]
    rw [Set.mem_ofPred_eq] at hω
    intro hY
    apply hω
    obtain ⟨A', h1, h2, h3, h4⟩ := large_event (QD.Lib.M8Stretch.isHermitian_hermitianBM S W _ ω) hsmall hJ0 hs hs1
      hM1 hctr hLpos (by linarith) hN2 hk hNk hs0 hs2 hRb hQc hradQ hthr hY
    exact ⟨A', h1, h2.trans hNS, h3, h4⟩
  · exact ENNReal.ofReal_le_ofReal hfinL

/-- The radius in the first case: `k ≤ ⌊c_rad log J / log(eM)⌋` once `(k + 1)(1 + log Θ) ≤ c_rad log J`, `M ≤ Θ`. -/
lemma radius_small {Θ J cRad : ℝ} {k : ℕ} (hsmall : M8.IsSmallOrbitalCase M Θ) (hΘ1 : 1 ≤ Θ) (hM1 : (1 : ℝ) ≤ M)
    (hrad : ((k : ℝ) + 1) * (1 + Real.log Θ) ≤ cRad * Real.log J) : k ≤ countRadius cRad J M := by
  have hMΘ : (M : ℝ) ≤ Θ := hsmall.trans (by
    calc Θ ^ ((10 : ℝ) ^ (-25 : ℤ)) ≤ Θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
      _ = Θ := Real.rpow_one Θ)
  have hl : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlM : Real.log M ≤ Real.log Θ := Real.log_le_log (by positivity) hMΘ
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlpos : 0 < Real.log (Real.exp 1 * M) := by rw [hl]; linarith
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hlpos, hl]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) * (1 + Real.log M) ≤ (k : ℝ) * (1 + Real.log Θ) := mul_le_mul_of_nonneg_left (by linarith) hk0
  have h2 : (k : ℝ) * (1 + Real.log Θ) ≤ ((k : ℝ) + 1) * (1 + Real.log Θ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Proposition 14.1 at one level, cube, site and energy, from the instantiated inputs and the conditions for large
`J` and `M`. -/
lemma level_bound {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {n : ℕ} {a0 : Fin 3 → ℤ} (hΛeq : Λ = cube a0 n) (c : Cond)
    (hcnn : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J E Θ Ccnt cbox cRad ctr Ctr Cdiag Cp ν D₁ b' cdens cloc a b A δ Cbulk B : ℝ} {k N NS j : ℕ}
    {x₀ : Fin 3 → ℤ} (hΘ : Θ = countTheta Ccnt J) (hCc0 : 0 < Ccnt) (hcbox : 0 < cbox) (hcR : cbox * Ccnt ≤ cRad)
    (hctr : 0 < ctr) (hk : 1 ≤ k) (hM1 : 1 ≤ M) (hJdef : J = lengthJ M B j) (hB2 : 2 ≤ B) (hCb0 : 0 ≤ Cbulk)
    (hab : a ≤ b) (hAx : ∀ x ∈ Set.Icc a b, |x| ≤ A) (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk j) (hx₀ : x₀ ∈ Λ)
    (hnJ : J ^ (80 : ℝ) ≤ n) (hN2 : 2 ≤ N) (hNk1 : k + 1 ≤ N)
    (hNk : 16 * (k : ℝ) * (Cdiag ^ 2 + 1) ≤ N * (ctr / 2) ^ 2) (hNS : N ≤ NS)
    (hJ2 : 2 ≤ J) (hΘ4 : 4 ≤ Θ) (hradJ : ((k : ℝ) + 1) * (1 + Real.log Θ) ≤ cRad * Real.log J)
    (hfit : 2 * Θ ^ (1.05 : ℝ) + 2 * |cbox| * Θ + 2 * k + 2 ≤ J ^ (80 : ℝ))
    (heta : 4 * J ^ (-2 : ℝ) ≤ Θ ^ (-2 : ℝ)) (hJ34 : J ^ (-2 : ℝ) ≤ 3 / 4)
    (hen : 1 + A / 2 + δ / 4 + J ^ (-2 : ℝ) ≤ b' * (1 - J ^ (-2 : ℝ)))
    (hfin : Real.exp (-((D₁ + 1) / Ccnt * Θ)) + |Cp| * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ J ^ (-D₁))
    (hbulk : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ min (1 / 2) (δ / (8 * (Cbulk + 1))))
    (hnobsM : ∀ Θ' : ℝ, Ccnt * (M : ℝ) ^ Numbers.lengthExp ≤ Θ' →
      (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) *
        (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ) * 100) +
        (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) ≤
      cbox * Θ' / Real.log (Real.exp 1 * M) - 1)
    (hthrM : ∀ J' : ℝ, Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J' →
      J' ^ (-ν) ≤ ctr / 32 / (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)))
    (hcells : (M : ℝ) ≤ Θ ^ (0.001 : ℝ) → ∀ c₀ ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube c₀ ε Θ ⊆ Λ →
      CellsHyp P (walkMatrix c Λ) W cdens cloc (normalizedShift J E).re Θ c₀ ε)
    (hcount : ∀ η, M8.InCountRange M Θ (10 / Ccnt) η → ∀ E' ∈ Set.Icc (-b') b', ∀ corner ε : Fin 3 → ℤ,
      (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube corner ε Θ ⊆ Λ → CellsHyp P (walkMatrix c Λ) W cdens cloc E' Θ corner ε →
      ∀ 𝒜, M8.IsPrescribedSites corner ε (100 * (k + 2) ^ 2 + 1) k 𝒜 →
      P (countFail (walkMatrix c Λ) W (ctr / 2) (max Ctr 1) Θ E' η (Real.exp (-(ν / Ccnt * Θ)))
        (M8.countCube corner ε Θ) (k * M) 𝒜) ≤ ENNReal.ofReal (Real.exp (-((D₁ + 1) / Ccnt * Θ))))
    (htrans : ∀ x σ' : Fin 3 → ℤ, x ∈ Λ → (∀ i, σ' i = 1 ∨ σ' i = -1) →
      M8.orientedBox x σ' 0 (M8.nObs M Θ cbox) ⊆ Λ →
      P (transFail (walkMatrix c Λ) W J E (M8.ellIn M Θ) (ctr / 200) ctr Ctr Cdiag Θ (M8.nObs M Θ cbox)
        (M8.orientedBox x σ' 0 (M8.nObs M Θ cbox))) ≤ ENNReal.ofReal (Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ))) :
    P {ω | ¬ ∃ A : Finset Λ, A.Nonempty ∧ A.card ≤ NS ∧ (∀ x ∈ A, supDist x₀ x.1 ≤ countRadius cRad J M) ∧
        CountOn J E ν k A (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (J ^ (-D₁)) ∧
      (M8.IsSmallOrbitalCase M Θ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        (∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ) →
        P {ω | ¬ CountOn J E ν k (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1)
          (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (J ^ (-D₁))) := by
  have hΘ1 : 1 ≤ Θ := by linarith
  have hJ1 : 1 < J := by linarith
  have hJ0 : 0 < J := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hJexp : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J := by
    rw [hJdef]; exact QD.Lib.BulkInterval.lengthJ_zero_le hB1 j
  have hlogJ : (M : ℝ) ^ Numbers.lengthExp ≤ Real.log J := by rwa [Real.le_log_iff_exp_le hJ0]
  have hΘM : Ccnt * (M : ℝ) ^ Numbers.lengthExp ≤ Θ := by rw [hΘ]; exact mul_le_mul_of_nonneg_left hlogJ hCc0.le
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hJ2' : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hJ2lt : J ^ (-2 : ℝ) < 1 := by linarith
  have hs : 0 < timeOf J := by unfold timeOf; linarith
  have hs1 : timeOf J ≤ 1 := by unfold timeOf; linarith
  have hcb0 : 0 ≤ 2 * |cbox| * Θ := by positivity
  have hp105 : 0 ≤ 2 * Θ ^ (1.05 : ℝ) := by positivity
  have hsymm : ∀ x y : Λ, walkMatrix c Λ x y = walkMatrix c Λ y x := fun x y => QD.Lib.Walk.walkMatrix_symm x y
  have hfar : ∀ x y : Λ, x ≠ y → ¬ (nnGraph Λ).Adj x y → walkMatrix c Λ x y = 0 :=
    fun x y hxy h => QD.Lib.CubeLaw.walk_far c hcnn hdeg hxy h
  have hlogΘ : 0 ≤ 1 + Real.log Θ := by have := Real.log_nonneg hΘ1; linarith
  have hCpy : Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ |Cp| * (1 + Real.log Θ) * Real.exp (-2 * Θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cp) hlogΘ) (Real.exp_pos _).le
  have key : M8.IsSmallOrbitalCase M Θ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      (∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ) →
      P {ω | ¬ CountOn J E ν k (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1)
        (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (J ^ (-D₁)) := by
    intro hsmall σ hσ hline
    have hEs : (normalizedShift J E).re ∈ Set.Icc (-b') b' :=
      energy_window hCb0 hJ2' hJ2lt (QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAx hE)
        (QD.Lib.BulkInterval.bulkEnlargement_le hB2 hCb0 j (hbulk.trans (min_le_left _ _)))
        (Real.rpow_nonneg (Real.exp_pos _).le _) (hbulk.trans (min_le_right _ _)) hen
        (normalizedShift_bounds hJ0 hs hs1 E).2.2
    exact small_key hW hΛeq (walkMatrix c Λ) hsymm hfar hΘ hCc0 hJ1 hΘ4 hM1 hctr hsmall hσ hline
      (by linarith) heta hJ34 hEs hcells hcount htrans hfin
  refine ⟨?_, key⟩
  by_cases hsmall : M8.IsSmallOrbitalCase M Θ
  · have hn2k : 2 * (k + 1) ≤ n := by
      have h1 : (2 * (k + 1) : ℝ) ≤ n := by linarith
      exact_mod_cast h1
    obtain ⟨σ, hσ, hline⟩ := exists_line_in_cube (hΛeq ▸ hx₀) hn2k
    have hlineΛ : ∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ := fun t ht => hΛeq ▸ hline t ht
    have hrad : k ≤ countRadius cRad J M := radius_small hsmall hΘ1 hM1r hradJ
    refine le_trans (measure_mono fun ω hω => ?_) (key hsmall σ hσ hlineΛ)
    rw [Set.mem_ofPred_eq] at hω ⊢
    intro hc'
    apply hω
    have h0 : (⟨x₀, hx₀⟩ : Λ) ∈ Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1 :=
      Finset.mem_filter.2 ⟨Finset.mem_attach _ _, 0, Nat.zero_le _, by simp⟩
    refine ⟨Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1, ⟨_, h0⟩,
      (card_line_le (fun t : ℕ => x₀ + ((t : ℤ) * σ) • Pi.single 1 1) k).trans (hNk1.trans hNS), fun x hx => ?_, hc'⟩
    obtain ⟨t, ht, he⟩ := (Finset.mem_filter.1 hx).2
    rw [he]
    exact ((supDist_line_le x₀ hσ t).trans ht).trans hrad
  · have hfinL : Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ) ≤ J ^ (-D₁) := by
      have := Real.exp_pos (-((D₁ + 1) / Ccnt * Θ))
      linarith
    exact large_clause hΛeq (walkMatrix c Λ) hΘ hcbox hcR hJ1 hΘ1 hM1 hctr hk hsmall hx₀ hN2 hNk hNS
      (hnobsM Θ hΘM) (by linarith) (hthrM J hJexp) htrans hfinL

end QD.M9CountstepClaim
