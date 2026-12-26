module

public import QD.Proofs.M11Averages.SampleRes
public import QD.Proofs.M11Averages.Coeff
public import QD.Lib.M11CorrectorsAt.AtLength
public import QD.Lib.M11CorrectorsAt.Consts

/-!
# Lemma 16.10: (16.30) on every sample (proof of Lemma 16.10)

For a (C3) sample (with the facts of `EllipticClaim` there) and a box `Q` with sides at least `J^{125}`, the sum of the box
norms of the fields of Lemma 16.9 is at most `216(1 - q)^{-1} + 408`, `q = √(1 - 2α(1 - α)c_*/2)`, `α = 4/(4 + c_*)`:
the bounds of `Sample` and `SampleRes` with `ℓ = J^{125} ≥ J^{123} ≥ (k + 4)·step ≥ (k + 2)(4R + 2 + N)`, `|a_J| ≤ 2`
(`Coeff`) and `|ϖ_J - ρ_J| ≤ 10`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.HomogStat QD.Lib.InputShift
open QD.Lib.M11CorrectorFields.L2Setting (al)
open QD.Lib.M11CorrectorsAt

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {cstar Rmin Cp ε : ℝ}

/-- The constant of (16.30). -/
noncomputable def cAvg (cstar : ℝ) : ℝ := 216 * (1 / (1 - qrate (al cstar) (cstar / 2))) + 408

lemma al_pos (hc : 0 < cstar) : 0 < al cstar := by
  rw [al]
  positivity

lemma al_lt_one (hc : 0 < cstar) : al cstar < 1 := by
  rw [al, div_lt_one (by linarith)]
  linarith

lemma qrate_al_lt_one (hc : 0 < cstar) : qrate (al cstar) (cstar / 2) < 1 :=
  qrate_lt_one (al_pos hc) (al_lt_one hc) (by linarith)

lemma abs_massJ_le (hM : 1 ≤ M) [IsProbabilityMeasure P] : |massJ P sol E J| ≤ 5 := by
  have h : ∀ ω, ‖auxMass sol E J ω 0‖ ≤ 5 := fun ω => by
    rw [Real.norm_eq_abs]
    linarith [abs_auxMass_le sol E J ω 0, massClipRadius_abs_le hM]
  have := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall h)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

lemma abs_mass_sub_le (hM : 1 ≤ M) [IsProbabilityMeasure P] (ω : Input M) :
    |auxMass sol E J ω 0 - massJ P sol E J| ≤ 10 := by
  have h1 := abs_auxMass_le sol E J ω 0
  have h2 := massClipRadius_abs_le hM
  have h3 := abs_massJ_le (P := P) (sol := sol) (E := E) (J := J) hM
  have := abs_sub (auxMass sol E J ω 0) (massJ P sol E J)
  linarith

lemma rangeN_eq (J : ℝ) : rangeN J = rowRange J := rfl

/-- **(16.30) on one sample.** -/
theorem sample_sum_le (hM : 1 ≤ M) (S : L2Setting P sol E J (rangeN J) cstar Rmin Cp) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCoeffMatrixJ P sol E J A) {R k : ℕ} (hR : 2 ≤ R) (hrad : ((k : ℝ) + 4) * step J R ≤ J ^ (123 : ℝ))
    {ω : Input M} (hell : EllipticAt sol E J cstar ε ω) {Q : Finset Site} (hQ : IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q) :
    (∑ i : Fin 3, (boxRms Q (lat (corrPt sol E J (al cstar) R i k) ω) +
      (R : ℝ)⁻¹ * boxRms Q (fun x (_ : Unit) => corrV sol E J (al cstar) R i k (inputShift x ω)))) +
    (boxRms Q (fun x (_ : Unit) => corrRes0 sol E J R (massJ P sol E J) (inputShift x ω)) +
      (R : ℝ)⁻¹ * boxRms Q (fun x => corrSig0 sol E J R (massJ P sol E J) (inputShift x ω))) +
    (∑ i : Fin 3, (boxRms Q (fun x => corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k (inputShift x ω)) +
      (R : ℝ)⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) =>
        corrSig sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k (inputShift x ω) kl.1 kl.2))) ≤ cAvg cstar := by
  have := S.prob
  have hc := S.cs
  have hJ : (18 : ℝ) ≤ J := S.hJ
  obtain ⟨hpoly, hdeg, h0R⟩ := S.phi R hR
  have hN : J ^ (101 : ℝ) ≤ rangeN J := Nat.le_ceil _
  have hω := sampleOK_of hell hN hc.le
  have hcov := hell.2.2.2.2
  have hα0 := (al_pos hc).le
  have hα1 := (al_lt_one hc).le
  have hq := qrate_al_lt_one hc
  have hk : (((k + 2) * (4 * R + 2 + rangeN J) : ℕ) : ℝ) ≤ J ^ (125 : ℝ) := by
    have h1 : (((k + 2) * (4 * R + 2 + rangeN J) : ℕ) : ℝ) ≤ ((k : ℝ) + 4) * step J R := by
      rw [step, rangeN_eq]
      push_cast
      have h0 : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have h2 : J ^ (123 : ℝ) ≤ J ^ (125 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  set K := 1 / (1 - qrate (al cstar) (cstar / 2))
  have hpt := fun i => rms_pt hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk (k := k) i
  have hv := fun i => rms_v hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk (k := k) i
  have hb : (0 : ℝ) ≤ 10 := by norm_num
  have hg : ∀ ω', |auxMass sol E J ω' 0 - massJ P sol E J| ≤ 10 := abs_mass_sub_le hM
  have hY0 := rms_Y0 (ω := ω) hR h0R hpoly hdeg hQ hk hb hg
  have hS0 := rms_Sig0 (ω := ω) hR h0R hpoly hdeg hQ hk hb hg
  have ha : ∀ i j, |(A *ᵥ Pi.single i 1) j| ≤ 2 := fun i j => by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact abs_entry_le S hA j i
  have hY := fun i => rms_Y hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk (ha i) i
  have hS := fun i => rms_Sig hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk (ha i) i
  have e1 : ∀ i, lat (corrPt sol E J (al cstar) R i k) ω = lat (iterF sol E J (al cstar) R (uF i) (k + 1)) ω :=
    fun _ => rfl
  simp only [e1]
  simp only [Fin.sum_univ_three]
  rw [cAvg]
  linarith [hpt 0, hpt 1, hpt 2, hv 0, hv 1, hv 2, hY 0, hY 1, hY 2, hS 0, hS 1, hS 2]

end QD.M11Averages

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.HomogStat QD.Lib.InputShift
open QD.Lib.M11CorrectorFields.L2Setting (al)

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {cstar Rmin Cp ε : ℝ}

lemma ceil_rpow_120 (J : ℝ) : ⌈J ^ (120 : ℝ)⌉₊ = ⌈J ^ (120 : ℕ)⌉₊ := by
  rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **(16.30)** in the form of the statement, for the fields of `QD.Lib.M11CorrectorsAt.fields_at`. -/
theorem averages_of (hM : 1 ≤ M) (S : L2Setting P sol E J (rangeN J) cstar Rmin Cp) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCoeffMatrixJ P sol E J A) {k : ℕ} (hR : 2 ≤ ⌈J ^ (120 : ℕ)⌉₊)
    (hrad : ((k : ℝ) + 4) * step J ⌈J ^ (120 : ℕ)⌉₊ ≤ J ^ (123 : ℝ))
    (hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) → EllipticAt sol E J cstar ε ω)
    {C : ℝ} (hC : cAvg cstar ≤ C) :
    let R : ℕ := ⌈J ^ (120 : ℕ)⌉₊
    let v : Fin 3 → Input M → ℝ := fun i => corrV sol E J (al cstar) R i k
    let w : Fin 3 → Input M → ℝ := fun i => corrW sol E J (al cstar) R i k
    let Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ := fun i => corrSig sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k
    let Sig₀ : Input M → Fin 3 → ℝ := corrSig0 sol E J R (massJ P sol E J)
    let Y : Fin 3 → Input M → Option (Fin 3) → ℝ := fun i => corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k
    let Y₀ : Input M → ℝ := corrRes0 sol E J R (massJ P sol E J)
    let pt : Fin 3 → Input M → Option (Fin 3) → ℝ := fun i ω c =>
      match c with
      | some i' => (Pi.single i 1 : Fin 3 → ℝ) i' + fieldGrad inputShift (v i) ω i'
      | none => w i ω
    let Rc : ℝ := ⌈J ^ (120 : ℝ)⌉₊
    ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
    ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      let at₁ : (Input M → ℝ) → Site → Unit → ℝ := fun F x _ => F (inputShift x ω)
      (∑ i : Fin 3, (boxRms Q (fun x => pt i (inputShift x ω)) + Rc⁻¹ * boxRms Q (at₁ (v i)))) +
        (boxRms Q (at₁ Y₀) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ C := by
  intro R v w Sig Sig₀ Y Y₀ pt Rc ω hc hd Q hQ at₁
  have hpt : ∀ i, (fun x => pt i (inputShift x ω)) = lat (corrPt sol E J (al cstar) R i k) ω := fun i => by
    funext x c
    rcases c with _ | j
    · exact (corrPt_none sol E J (al cstar) R i k _).symm
    · exact (corrPt_some sol E J (al cstar) R i k _ j).symm
  have hRc : Rc = (R : ℝ) := by
    change ((⌈J ^ (120 : ℝ)⌉₊ : ℕ) : ℝ) = ((⌈J ^ (120 : ℕ)⌉₊ : ℕ) : ℝ)
    rw [ceil_rpow_120]
  simp only [hpt, hRc]
  exact (sample_sum_le hM S hA hR hrad (hell ω hc hd) hQ).trans hC

end QD.M11Averages
