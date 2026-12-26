module

public import QD.Lib.M11CorrectorFields.StatRes
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.M11CorrectorFields.Radii

/-!
# Library: Lemma 16.9 at one length, with the fields named

`correctorsAtLength`: in the setting `L2Setting` of the stationary bounds, with the facts of Proposition 16.1 on the minimizers and the
scalar
bound of Lemma 16.8 for `Y_0 = Φ_R(𝓛)(ϖ_J - ρ_J)`, the fields `v`, `w`, `Σ_i`, `Σ_0`, `Y_i`, `Y_0` of
`QD.Lib.M11CorrectorFields` (with `a = A e_i`, `ρ = ρ_J`) satisfy the clauses of Lemma 16.9 with the radius `Rad` and the
bound `Bd` (`Clauses`), given `(k + 4)·step ≤ Rad`, `J^{101} + 4R + 2 ≤ Rad` and `80((n + 1)X + T) + B_sc ≤ Bd`.
The fields are named in the conclusion, so that Lemma 16.10 can prove further properties of the same fields. Generalized from
the proof of Lemma 16.9: there the conclusion is the existential.
-/

@[expose] public section

open MeasureTheory Matrix QD.Lib.StatField QD.Lib.HomogStat QD.Lib.M11CorrectorFields
open QD.Lib.M11CorrectorFields.L2Setting (al)

namespace QD.Lib.M11CorrectorsAt

variable {M : ℕ}

lemma abs_clipTo_le (r t : ℝ) : |clipTo (1 - r) (1 + r) t| ≤ 1 + |r| := by
  have h1 := le_abs_self r
  have h2 := neg_abs_le r
  rw [clipTo, abs_le]
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩

lemma abs_auxMass_le (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (x : Site) :
    |auxMass sol E J ω x| ≤ 1 + |massClipRadius M| := by
  unfold auxMass
  exact abs_clipTo_le _ _

lemma stNorm_unit_le {P : Measure (Input M)} [IsProbabilityMeasure P] {Y : Input M → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ω, |Y ω| ≤ b) : stNorm P (fun ω (_ : Unit) => Y ω) ≤ b := by
  rw [stNorm, stInner]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← Real.sqrt_mul_self hb]
  refine Real.sqrt_le_sqrt ?_
  calc ∫ ω, Y ω * Y ω ∂P ≤ ∫ _ω, b * b ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_self_nonneg _) (integrable_const _)
          (ae_of_all _ fun ω => ?_)
        change Y ω * Y ω ≤ b * b
        rw [← abs_mul_abs_self (Y ω)]
        exact mul_self_le_mul_self (abs_nonneg _) (h ω)
    _ = b * b := by simp

variable {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {cstar Rmin Cp : ℝ}

/-- The clauses of Lemma 16.9 (`QD.M11Correctors.Stmt`) for the fields `v, w, Σ_i, Σ_0, Y_i, Y_0`, the radius `Rad` and the
bound `Bd`. -/
def Clauses (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (Rad Bd : ℝ)
    (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ) : Prop :=
  let pt : Fin 3 → Input M → Option (Fin 3) → ℝ := fun i ω c =>
    match c with
    | some i' => (Pi.single i 1 : Fin 3 → ℝ) i' + fieldGrad inputShift (v i) ω i'
    | none => w i ω
  (∀ i, HasInputRadius Rad (v i) ∧ HasInputRadius Rad (w i) ∧ HasInputRadius Rad (Sig i) ∧
    HasInputRadius Rad (Y i)) ∧
  HasInputRadius Rad Sig₀ ∧ HasInputRadius Rad Y₀ ∧
  (∀ i ω k l, Sig i ω k l = -Sig i ω l k) ∧
  (∀ i c, MemLp (fun ω => pt i ω c) 2 P ∧ MemLp (fun ω => Y i ω c) 2 P) ∧ MemLp Y₀ 2 P ∧
  (∀ i ω c, statApply sol E J (pt i) ω c =
    (match c with
      | some i' => (A *ᵥ Pi.single i 1) i' + tensorDiv inputShift (Sig i) ω i'
      | none => 0) + Y i ω c) ∧
  (∀ ω, auxMass sol E J ω 0 - massJ P sol E J = fieldDiv inputShift Sig₀ ω + Y₀ ω) ∧
  ∀ (i : Fin 3) (u : stGradClosure P) (w' : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w' →
    let p := edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w' : Input M → ℝ)
    stNorm P (fun ω c => pt i ω c - p ω c) + stNorm P (fun ω (_ : Unit) => Y₀ ω) + ∑ i' : Fin 3, stNorm P (Y i') ≤
      Bd

/-- **Lemma 16.9 at one length.** -/
theorem correctorsAtLength (S : L2Setting P sol E J N cstar Rmin Cp) {R : ℕ} (hR : 2 ≤ R) (k : ℕ) {Bsc Rad Bd : ℝ}
    (hsc : MemLp (phiROp inputShift R (fun ω => auxMass sol E J ω 0 - massJ P sol E J)) 2 P ∧
      stNorm P (fun ω (_ : Unit) => phiROp inputShift R (fun ω => auxMass sol E J ω 0 - massJ P sol E J) ω) ≤ Bsc)
    (hexist : ∀ ξ : Fin 3 → ℝ, ∃ (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J ξ u w)
    (hEL : ∀ (i : Fin 3) (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w →
        let p := edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w : Input M → ℝ)
        let Bp := statApply sol E J p
        (∀ c', MemLp (fun ω => Bp ω c') 2 P) ∧
        (fun ω => Bp ω none) =ᵐ[P] 0 ∧
        (∀ f : Input M → ℝ, MemLp f 2 P →
          ∫ ω, ∑ i' : Fin 3, Bp ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0) ∧
        ∀ A, IsCoeffMatrixJ P sol E J A → ∀ i' : Fin 3, (A *ᵥ Pi.single i 1) i' = ∫ ω, Bp ω (some i') ∂P)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCoeffMatrixJ P sol E J A)
    (hRad1 : ((k : ℝ) + 4) * step J R ≤ Rad) (hRad2 : J ^ (101 : ℝ) + 4 * R + 2 ≤ Rad)
    (hBd : 80 * ((((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * L2Setting.growth Cp ^ (k + 1))) +
        L2Setting.q cstar ^ (k + 1) * (L2Setting.q cstar / (1 - L2Setting.q cstar))) + Bsc ≤ Bd) :
    Clauses P sol E J A Rad Bd (fun i => corrV sol E J (al cstar) R i k) (fun i => corrW sol E J (al cstar) R i k)
      (fun i => corrSig sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k) (corrSig0 sol E J R (massJ P sol E J))
      (fun i => corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k) (corrRes0 sol E J R (massJ P sol E J)) := by
  have h0R := (S.phi R hR).2.2
  have hdeg := (S.phi R hR).2.1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs : 0 ≤ step J R := step_nonneg (J := J) (R := R)
  have hs1 : step J R ≤ Rad := by nlinarith
  have hrad := fun i => rad_corr (E := E) (al cstar) S.hJ S.solLocal hdeg (A *ᵥ Pi.single i 1) i k
  have hrad0 := rad_corr0 (R := R) S.hJ S.solLocal hdeg (E := E) (massJ P sol E J)
  unfold Clauses
  intro pt
  have hpt : ∀ i, pt i = corrPt sol E J (al cstar) R i k := by
    intro i
    funext ω c
    rcases c with _ | j
    · exact (corrPt_none sol E J (al cstar) R i k ω).symm
    · exact (corrPt_some sol E J (al cstar) R i k ω j).symm
  -- (16.27) for each direction
  have hst : ∀ (i : Fin 3) (u : stGradClosure P) (w' : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w' →
      stNorm P (fun ω c => corrPt sol E J (al cstar) R i k ω c - edgeScalarOf (Pi.single i 1)
          ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3)) (w' : Input M → ℝ) ω c) +
        stNorm P (corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k) ≤
      20 * ((((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * L2Setting.growth Cp ^ (k + 1))) +
        L2Setting.q cstar ^ (k + 1) * (L2Setting.q cstar / (1 - L2Setting.q cstar))) := by
    intro i u w' hmin
    obtain ⟨-, hnone, hperp, hmean⟩ := hEL i u w' hmin
    exact S.stNorm_corr_le hR _ i k u.2 hnone hperp (fun j => hmean A hA j)
  have hY : ∀ i, stNorm P (corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k) ≤
      20 * ((((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * L2Setting.growth Cp ^ (k + 1))) +
        L2Setting.q cstar ^ (k + 1) * (L2Setting.q cstar / (1 - L2Setting.q cstar))) := by
    intro i
    obtain ⟨u, w', hmin⟩ := hexist (Pi.single i 1)
    have h := hst i u w' hmin
    have h0 : 0 ≤ stNorm P (fun ω c => corrPt sol E J (al cstar) R i k ω c - edgeScalarOf (Pi.single i 1)
        ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3)) (w' : Input M → ℝ) ω c) :=
      Real.sqrt_nonneg _
    linarith
  refine ⟨fun i => ⟨rad_mono (hrad i).1 hRad1, rad_mono (hrad i).2.1 hRad1, rad_mono (hrad i).2.2.1 hRad1,
      rad_mono (hrad i).2.2.2.1 hRad1⟩, rad_mono hrad0.1 hRad2, rad_mono hrad0.2 hRad2,
    fun i ω k l => fluxTensor_antisymm R _ ω k l, fun i c => ⟨?_, S.l2_corrRes h0R _ i k c⟩, ?_,
    fun i ω c => ?_, fun ω => auxMass_sub sol E J R _ ω, ?_⟩
  · rw [hpt i]
    exact S.l2_corrPt R i k c
  · rw [corrRes0_eq sol E J h0R]
    exact hsc.1
  · rw [hpt i]
    exact statApply_corrPt sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k ω c
  · intro i u w' hmin p
    have h1 := hst i u w' hmin
    have h2 : stNorm P (fun ω (_ : Unit) => corrRes0 sol E J R (massJ P sol E J) ω) ≤ Bsc := by
      rw [corrRes0_eq sol E J h0R]
      exact hsc.2
    have h3 := hY 0
    have h4 := hY 1
    have h5 := hY 2
    rw [hpt i]
    change stNorm P (fun ω c => corrPt sol E J (al cstar) R i k ω c - edgeScalarOf (Pi.single i 1)
          ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3)) (w' : Input M → ℝ) ω c) +
        stNorm P (fun ω (_ : Unit) => corrRes0 sol E J R (massJ P sol E J) ω) +
        ∑ i' : Fin 3, stNorm P (corrRes sol E J (al cstar) R (A *ᵥ Pi.single i' 1) i' k) ≤ Bd
    rw [Fin.sum_univ_three]
    have h6 : 0 ≤ stNorm P (corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k) := Real.sqrt_nonneg _
    linarith

end QD.Lib.M11CorrectorsAt
