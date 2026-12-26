module

public import QD.Statements.M11.M11Averages
public import QD.Statements.M11.M11Correctors
public import QD.Statements.M1.Stability
public import QD.Lib.M11CorrectorsAt
public import QD.Lib.M9FullCore.DirProb
public import QD.Proofs.M11Averages.Final

/-!
# Lemma 16.10: spatial averages of the correctors

The fields are those of Lemma 16.9, named by `QD.Lib.M11CorrectorsAt.fields_at` (the library form of its proof),
with all its clauses; the constants are `c_st' = min(c_st, 1)` and `C' = c_avg + |C| + 4`.

* (16.30): `averages_of` (`Averages`), on every (C3) sample, from the box bounds of the truncated iteration.
* (16.31): `small_of` (`Small`): the subboxes of each cell in eight parity classes (`Subbox`), independence by
  Lemma 16.4 through the filled restriction to the enlargement of a subbox (`Fill`), measurability of the residuals on
  (C3) inputs (`Meas`, `CellMeas`), means `‖Y‖²_st` by stationarity, Hoeffding in each class (`Hoeff`, `CellProb`), the
  weights `≤ 64J^{-75}` (`Cells`); then the union over `≤ 8r^{12}` cells and the bound of `J^N e^{-κJ^a}`
  (`Final`, `Tail`) with `C_D = cTail B D (75 - 4c_av) (1/(2048 c_avg⁴))`.

The inputs `QD.M11Correctors.Stmt` and `QD.Stability.Stmt` are not used: the fields come from the library form of the proof of
Lemma 16.9, and the uniqueness of Proposition 5.1 enters through `EllipticClaim` and the measurability of the solutions.
-/

@[expose] public section

open MeasureTheory Filter QD.Lib.StatField QD.Lib.HomogStat QD.Lib.M11CorrectorFields QD.Lib.M11CorrectorsAt
  QD.M11Averages
open QD.Lib.M11CorrectorFields.L2Setting (al)

theorem QD.M11Averages.proof : QD.M11Correctors.Stmt → QD.M11Inputs.Stmt → QD.M11Projection.Stmt → QD.PHomog.Stmt →
    QD.Stability.Stmt → QD.EllipticClaim.Stmt → QD.ExistPhiRPoly.Stmt → QD.ExistStatEnergy.Stmt →
    QD.M11Averages.Stmt := by
  intro _hCorr hInputs hProj hPH _hStab hEC hPhi hEx cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨ν, γ, hν, hγ, Cemp₀, qS, m₀, hF⟩ :=
    fields_at hInputs hProj hPH hEC hPhi hEx cstar hc0 hc12 lo hi hlo hlohi hhi
  refine ⟨ν, γ, hν, hγ, Cemp₀, qS, m₀, fun p hp hk1 hk2 hk3 hk4 hν' hγ' Cemp hCemp hq hqm hm => ?_⟩
  obtain ⟨cst, Cc, hcst, hF⟩ := hF p hp hk1 hk2 hk3 hk4 hν' hγ' Cemp hCemp hq hqm hm
  have hB1 : 1 ≤ p.B := QD.Lib.M9FullCore.one_le_B hp
  have hAvg := cAvg_pos hc0
  refine ⟨min cst 1, cAvg cstar + |Cc| + 4, lt_min hcst one_pos, fun Rdep => ?_⟩
  obtain ⟨M₀, hF⟩ := hF Rdep
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1
    (QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_ge_atTop ((Rdep : ℝ) + 4)))
  refine ⟨max M₀ (max M₂ 1), fun _ _ => 0, fun cav D => cTail p.B D (75 - 4 * cav) (1 / (2048 * cAvg cstar ^ 4)), ?_⟩
  intro μ hμ M hM E hE j J P sol hsol hloc A hA
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hJR : (Rdep : ℝ) + 4 ≤ J := hM₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) j
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨k, Rmin, Cp, ε, S, hell, hrad, hR2, hexist, hCl⟩ := hF μ hμ M hM0 E hE j sol hsol hloc A hA
  obtain ⟨hr, hr0, hr0', hanti, hL2, hL20, hres, hmass, hst⟩ := hCl
  have hJ : (18 : ℝ) ≤ J := S.hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have := S.prob
  refine ⟨_, _, _, _, _, _, hr, hr0, hr0', hanti, hL2, hL20, hres, hmass, fun i u w' hmin => ⟨?_, ?_, ?_⟩⟩
  · -- (16.27)
    refine (hst i u w' hmin).trans ?_
    have h1 : J ^ (-cst) ≤ J ^ (-min cst 1) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (neg_le_neg (min_le_left _ _))
    have h2 : 0 ≤ J ^ (-cst) := (Real.rpow_pos_of_pos hJ0 _).le
    calc Cc * J ^ (-cst) ≤ |Cc| * J ^ (-cst) := mul_le_mul_of_nonneg_right (le_abs_self _) h2
      _ ≤ |Cc| * J ^ (-min cst 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ (cAvg cstar + |Cc| + 4) * J ^ (-min cst 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hJ0 _).le
  · -- (16.30)
    exact averages_of hM1 S hA hR2 hrad hell (by linarith [abs_nonneg Cc])
  · -- (16.31)
    intro cav D hcav0 hcav hD _ r hr1 hr2 a₀ _ Pt hPt
    have hr1' : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr1
    have hB0 : 0 ≤ p.B := by linarith
    have hs0 : 0 ≤ timeOf J := timeOf_nonneg hJ1
    have hs1 : timeOf J ≤ 1 := timeOf_le_one hJ0
    have hz : 0 < (auxParam E J).im := auxParam_im_pos hJ0
    have hMpos : 0 < M := hM1
    obtain ⟨u₀, w₀, hmin₀⟩ := hexist (Pi.single 0 1)
    have hstY := hst 0 u₀ w₀ hmin₀
    have h := small_of (indepHyp_of hInputs hμ hM1) S.shift (c3_ae hμ) hJ hJR hr0' (fun i => (hr i).2.2.2)
      (sMeas_corrRes0 hMpos hc0.le hs0 hs1 hz hsol _ _)
      (fun i => fMeas_corrRes hMpos hc0.le hs0 hs1 hz hsol _ _ _ _ _) hL20 (fun i c => (hL2 i c).2) hAvg
      (fun ω hω Q hQ => (rms_le_cAvg hM1 S hA hR2 hrad (hell ω hω.1 hω.2) hQ).1)
      (fun ω hω Q hQ => (rms_le_cAvg hM1 S hA hR2 hrad (hell ω hω.1 hω.2) hQ).2)
      (Cc := Cc) (cst := cst) (C := cAvg cstar + |Cc| + 4) (cav := cav)
      (by dsimp only at hstY; refine le_trans ?_ hstY; rw [add_assoc]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (hcav.le.trans (min_le_left _ _)) (by linarith) Pt (fun Q hQ => (hPt Q hQ).1)
    exact h.trans (final_bound (card_parts_le hr1' Pt) hJ hr1' hr2 hB0 hD
      (lt_of_lt_of_le hcav (min_le_right _ _)) hAvg)
