module

public import QD.Statements.M11.M11Correctors
public import QD.Statements.M11.M11Inputs
public import QD.Statements.M11.M11Projection
public import QD.Statements.M11.PHomog
public import QD.Statements.M11.EllipticClaim
public import QD.Statements.Exist.ExistPhiRPoly
public import QD.Statements.Exist.ExistStatEnergy
public import QD.Lib.LengthLarge
public import QD.Proofs.M11Correctors.AtLength
public import QD.Proofs.M11Correctors.Consts

/-!
# Lemma 16.9 

`QD.M11Correctors.proof`. The fields are those of `QD.Lib.M11CorrectorFields` (the truncated iteration
`p̃_{k+1} = (e_i + ∂v, w)`, `v = Υ_R(𝓛)∂*(𝒦p̃_k)_e`, `w = (𝒦p̃_k)_s`, `Σ_i = Υ_R(𝓛)(∂_k y_l - ∂_l y_k)`, `Σ_0 = ∂Υ_R(𝓛)(ϖ_J - ρ_J)`),
with `R = ⌈J^{120}⌉`, `R_min = 2⌈J^{101}⌉ + 2`, `k_prj = ⌊log J / log G⌋`; `QD.M11Correctors.correctorsAtLength` gives the clauses at one
length and `QD.M11Correctors.corr_final_le` the constants `c_st = min(17, -log q / log G)`, `C = 720C_pG + 5C_p + 80/(1 - q)`.

Inputs: `EllipticClaim` (the facts on the (C3) samples) with Lemma 16.4 (translation invariance) and `ExistStatEnergy` give the
stationary setting (`l2Setting_of`); Lemma 16.8 gives the projection bound and the bound of `Y_0`; `ExistPhiRPoly` the
polynomials; Proposition 16.1 the minimizers, their Euler-Lagrange equations and the integrability of `ϖ_J`.
-/

public section

open MeasureTheory Filter QD.Lib.StatField QD.Lib.HomogStat QD.Lib.M11CorrectorFields

theorem QD.M11Correctors.proof : QD.M11Inputs.Stmt → QD.M11Projection.Stmt → QD.PHomog.Stmt → QD.EllipticClaim.Stmt →
    QD.ExistPhiRPoly.Stmt → QD.ExistStatEnergy.Stmt → QD.M11Correctors.Stmt := by
  intro hInputs hProj hPH hEC hPhi hEx cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨Cpr₀, Cbulk₀, hEC⟩ := hEC cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₁, qS₁, m₁, hEC⟩ := hEC Cpr₀ Cbulk₀ le_rfl le_rfl
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Cemp₂, qS₂, m₂, hEx⟩ := hEx cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨ν₃, γ₃, hν₃, hγ₃, Cemp₃, qS₃, m₃, hPH⟩ := hPH cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨Cproj, hProj⟩ := hProj cstar
  refine ⟨min ν₁ (min ν₂ ν₃), min γ₁ (min γ₂ γ₃), lt_min hν₁ (lt_min hν₂ hν₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun x y z => max (Cemp₁ x y z) (max (Cemp₂ x y z) (Cemp₃ x y z)),
    fun t => max (qS₁ t) (max (qS₂ t) (qS₃ t)), fun t => max (m₁ t) (max (m₂ t) (m₃ t)), ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hq hqm hm
  obtain ⟨CG₀, hCG⟩ := hEC p hp hk1 hk2 hk3 hk4 (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm)
  obtain ⟨Ce, Me, hEll⟩ := hCG CG₀ le_rfl
  have hEx := hEx p hp hk1 hk2 hk3 hk4 (hν.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Cemp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hCemp)) ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) hqm
    ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨_CPH, hPH⟩ := hPH p hp hk1 hk2 hk3 hk4 (hν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Cemp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCemp)) ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) hqm
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hB : 1000 < p.B := by
    obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp
    have h : 1000 * p.b₃ < p.B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBmax
    linarith only [h, hb₃]
  intro B
  -- the constants
  set Cp := max Cproj 0 with hCp
  set q := L2Setting.q cstar with hqdef
  set G := max (L2Setting.growth Cp) 2 with hG
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hG2 : 2 ≤ G := le_max_right _ _
  have hg1 : 1 ≤ L2Setting.growth Cp := by
    have := approxConst_nonneg hCp0
    rw [L2Setting.growth]
    linarith
  refine ⟨min 17 (-Real.log q / Real.log G), 720 * Cp * G + 5 * Cp + 80 / (1 - q),
    lt_min (by norm_num) (div_pos (neg_pos.2 (Real.log_neg hq0 hq1)) (QD.M11Correctors.log_G_pos hG2)), fun Rdep => ?_⟩
  obtain ⟨M₂, hEx⟩ := hEx Rdep
  obtain ⟨M₃, hPH⟩ := hPH Rdep
  obtain ⟨M₄, hProj⟩ := hProj Rdep
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.1
    (QD.Lib.LengthLarge.eventually_forall_lengthJ (by linarith : (1 : ℝ) ≤ p.B) (eventually_ge_atTop (18 : ℝ)))
  refine ⟨max (max Me M₂) (max (max M₃ M₄) (max M₅ 1)), fun μ hμ M hM E hE j => ?_⟩
  have hMe : Me ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM₃ : M₃ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hM₄ : M₄ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hM₅' : M₅ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  intro J P sol hsol hloc A hA
  have hJ : (18 : ℝ) ≤ J := hM₅ M hM₅' j
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hE' : E ∈ intervalSym (Set.Icc lo hi) := mem_intervalSym_of_mem hlo hhi hE
  have := isProbabilityMeasure_inputLaw (M := M) hμ
  have hinv := (hInputs μ cstar Rdep hμ M hM1).2.1
  have hES := hEx μ hμ M hM₂ E hE' j sol hsol
  have hE1 := (hEll M hMe E hE' j).1 sol hsol
  have hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
      EllipticAt sol E J cstar (Ce * (M : ℝ) ^ (-(0.389 : ℝ))) ω := by
    intro ω h1 h2
    obtain ⟨hd, hq', hs, hr', -, hcov⟩ := hE1 ω h1 h2
    exact ⟨hd, hq', hs, hr', fun z x a y b => (hcov z x).1 a y b⟩
  have hphi : ∀ R : ℕ, 2 ≤ R → (∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) ∧
      (phiRPoly R).natDegree ≤ 2 * R ∧ (phiRPoly R).eval 0 = 1 := fun R hR =>
    ⟨fun t h0 h12 => ((hPhi R hR).1 t h0 h12).1, (hPhi R hR).2.1, (hPhi R hR).2.2⟩
  -- the radii
  have h101 : (4 : ℝ) ≤ J ^ (101 : ℝ) := by
    have : (18 : ℝ) ≤ J ^ (101 : ℝ) := by
      calc (18 : ℝ) ≤ J := hJ
        _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
        _ ≤ J ^ (101 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    linarith
  have hrow : (rowRange J : ℝ) ≤ J ^ (101 : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hrow' : J ^ (101 : ℝ) ≤ rowRange J := Nat.le_ceil _
  set Rmin : ℝ := 2 * (rowRange J : ℝ) + 2 with hRmin
  have hlen : lengthJ M B j ^ (101 : ℝ) ≤ Rmin := by
    change J ^ (101 : ℝ) ≤ Rmin
    linarith
  have hproj : ProjBound P Rmin Cp := by
    intro r hr R hR F hFr hF
    obtain ⟨-, -, h3⟩ := (hProj μ hμ M hM₄ B r j (by linarith) (hlen.trans hr) R hR).1 F hFr hF (memLp_edge hF)
    refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_min zero_le_one (Real.rpow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) _))) (Real.sqrt_nonneg _))
  have S := l2Setting_of hμ hinv hJ hloc hell (fun F hF => (hES F hF).1) hphi (by linarith) (by linarith) hCp0 hproj
  -- the truncation and the number of steps
  set R : ℕ := ⌈J ^ (120 : ℕ)⌉₊ with hRdef
  have hR120 : J ^ (120 : ℕ) ≤ R := Nat.le_ceil _
  have hR1 : (R : ℝ) ≤ J ^ (120 : ℕ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJ120 : (18 : ℝ) ≤ J ^ (120 : ℕ) := hJ.trans (le_self_pow₀ hJ1 (by norm_num))
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  set k := QD.M11Correctors.kPrj G J with hk
  have hk4 := QD.M11Correctors.kPrj_add_four_le hG2 hJ
  rw [← hk] at hk4
  obtain ⟨hRad1, hRad2⟩ := QD.M11Correctors.radii_le hJ hk4 hR1
  -- the scalar bound for `Y_0`
  have hint := (hPH μ hμ M hM₃ E hE' j sol hsol).1
  obtain ⟨-, -, -, hexist, -, hEL⟩ := hPH μ hμ M hM₃ E hE' j sol hsol
  have hmb : ∀ ω, |auxMass sol E J ω 0| ≤ 1 + |massClipRadius M| := fun ω =>
    QD.M11Correctors.abs_auxMass_le sol E J ω 0
  have hmc := QD.M11Correctors.massClipRadius_abs_le hM1
  have hml2 : MemLp (fun ω => auxMass sol E J ω 0) 2 P :=
    MemLp.of_bound hint.aestronglyMeasurable (1 + |massClipRadius M|)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hmb ω)
  have hmin0 : 0 ≤ min 1 ((J ^ (101 : ℝ) / R) ^ (3 / 2 : ℝ)) :=
    le_min zero_le_one (Real.rpow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) _)
  obtain ⟨hsc1, hsc2⟩ := (hProj μ hμ M hM₄ B (J ^ (101 : ℝ)) j (by linarith) le_rfl R hR2).2
    (fun ω => auxMass sol E J ω 0) (hasInputRadius_auxMass hJ hloc) hml2
  have hsc : MemLp (phiROp inputShift R (fun ω => auxMass sol E J ω 0 - massJ P sol E J)) 2 P ∧
      stNorm P (fun ω (_ : Unit) => phiROp inputShift R (fun ω => auxMass sol E J ω 0 - massJ P sol E J) ω) ≤
        Cp * min 1 ((J ^ (101 : ℝ) / R) ^ (3 / 2 : ℝ)) * (1 + |massClipRadius M|) := by
    refine ⟨hsc1, hsc2.trans ?_⟩
    have hY := QD.M11Correctors.stNorm_unit_le (P := P) (by positivity) hmb
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hmin0) hY (Real.sqrt_nonneg _) (by positivity)
  have hBsc : Cp * min 1 ((J ^ (101 : ℝ) / R) ^ (3 / 2 : ℝ)) * (1 + |massClipRadius M|) ≤ 5 * Cp / J ^ 17 := by
    have h := QD.M11Correctors.min_rpow_le_inv17 hJ1 hR120
    have h' : Cp * min 1 ((J ^ (101 : ℝ) / R) ^ (3 / 2 : ℝ)) ≤ Cp * (1 / J ^ 17) := mul_le_mul_of_nonneg_left h hCp0
    have e : 5 * Cp / J ^ 17 = Cp * (1 / J ^ 17) * 5 := by ring
    rw [e]
    exact mul_le_mul h' (by linarith) (by positivity) (by positivity)
  have hRmin3 : Rmin ≤ 3 * J ^ (101 : ℕ) := by
    have e : J ^ (101 : ℝ) = J ^ (101 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [← e]
    linarith
  have hBd := QD.M11Correctors.corr_final_le hJ hG2 hg1 (le_max_left _ _) hCp0 hq0 hq1 hR120 (by positivity) hRmin3 hBsc
  rw [← hk] at hBd
  exact QD.M11Correctors.correctorsAtLength S hR2 k hsc hexist hEL hA hRad1 hRad2 hBd
