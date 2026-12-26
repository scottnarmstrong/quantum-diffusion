module

public import QD.Statements.M7.Everylength
public import QD.Statements.M6.Initial
public import QD.Statements.M7.Longprofile
public import QD.Statements.M1.M1Grid
public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Proofs.M9Transport.StrictProb
public import QD.Proofs.M9Transport.GridChange
public import QD.Proofs.M9Transport.FirstStep.Diag
public import QD.Proofs.M9Transport.FirstStep.Numerics
public import QD.Lib.InputNorm
public import QD.Lib.LongRun
public import QD.Lib.CubeBox

/-!
# Lemma 14.8, Step 1: the first step `J_- = Θ^{b₀} < J₀`

"If `J_- = Θ^{b₀} < J₀`, then `J_- ≥ M^b` and `log(n'+1) = O_{b₅}(M^{0.9}) ≤ M^{0.95}` … Use Proposition 12.4 twice
on this cube … The diagonal bounds here follow from Proposition 10.1 up to `M^{100b/ν₀}` and thereafter from the block
changes starting at `M^b`. Gaussian block nets give the Hamiltonian bound. … the joint probability exceeds `1/4` by addition of
the two marginal exceptions".

`first_step`: the probability hypothesis of `QD.M9Imaginary.Stmt` (the strict family `StrictAt` at both imaginary parts,
jointly, with probability `> 1/4`) at a length `J_- ≥ M^b` that need not be a level, from Proposition 12.4, Proposition 10.3,
Proposition 11.6, Lemma 5.15 (the grid change) and `M7aBlockNetsClaim`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Transport

/-- **The first step** (proof of Lemma 14.8): for `J_- ≥ M^b` with `J_-^{90} ≤ n`, `log(n+1) ≤ M^{0.95}`, the strict
family of
Lemma 14.6 (threshold `M^{-0.40}`, crude constant `J_-^{0.8ν₀}`, a grid of level `ℓ_{J_-}`) holds at both parameters
`E_* + iη₁`, `E_* + iη₂` with probability greater than `1/4`. -/
theorem first_step (hEvery : QD.Everylength.Stmt) (hInit : QD.Initial.Stmt) (hLP : QD.Longprofile.Stmt)
    (hGrid : QD.M1Grid.Stmt) (hNets : QD.M7aBlockNetsClaim.Stmt) :
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
    ∃ (Cemp₀ : ℝ → ℝ → ℝ) (q₀₀ : ℝ → ℝ),
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ bL : ℝ, 10 ^ (3 : ℕ) / ν₀ < bL →
    ∀ Cemp : ℝ, Cemp₀ ν₀ bL ≤ Cemp → ∀ q₀ : ℕ, q₀₀ Cemp ≤ q₀ →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ Jm : ℝ, (M : ℝ) ^ bL ≤ Jm →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → Jm ^ (90 : ℝ) ≤ n →
      Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Es : ℝ, Es ∈ Set.Icc a b →
    ∀ η₁ η₂ : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η₁ → η₁ ≤ Jm ^ (-10 : ℝ) → (n : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ Jm ^ (-10 : ℝ) →
    ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢 →
      1 / 4 < P {ω | StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₁⟩
            (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∧
          StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₂⟩
            (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)} := by
  intro a b ha hab hb cstar hc0 hc1
  obtain ⟨CprE, hE⟩ := hEvery cstar hc0 hc1 a b ha hab hb
  obtain ⟨CprI, -, hI⟩ := hInit.2 a b ha hab hb cstar hc0 hc1
  obtain ⟨Cg, μ₀g, -, hμ₀g, hG⟩ := GridChange.grid_change hGrid cstar hc0 hc1 a b ha hab hb 6 (by norm_num)
  obtain ⟨Cn, cn, hCn, hcn, hN⟩ := QD.Lib.InputNorm.norm_input hNets
  refine ⟨max (max CprE CprI) 1, fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  obtain ⟨CempE, hE⟩ := hE Cpr ((le_max_left _ _).trans ((le_max_left _ _).trans hCpr))
  have hI := hI Cpr ((le_max_right _ _).trans ((le_max_left _ _).trans hCpr))
  choose CI hCI using hI
  choose qE hqE using hE
  have hL := fun (Cemp : ℝ) (h : 0 < Cemp) => QD.Lib.LongRun.long_run hLP hc0 hc1 ha hab hb hCpr1 h
  choose qL hqL using hL
  refine ⟨fun ν₀ bL => if h : 0 < ν₀ ∧ ν₀ ≤ 10 ^ (-16 : ℝ) ∧ 10 ^ (3 : ℕ) / ν₀ < bL then
      max (max CempE (CI ν₀ h.1 h.2.1 bL h.2.2)) 1 else 0,
    fun Cemp => if h : CempE ≤ Cemp ∧ 0 < Cemp then ((max (max (qE Cemp h.1) (qL Cemp h.2)) 4 : ℕ) : ℝ) else 0, ?_⟩
  intro ν₀ hν0 hν1 bL hbL Cemp hCemp q₀ hq₀
  dsimp only at hCemp hq₀
  rw [dite_eq_left ⟨hν0, hν1, hbL⟩] at hCemp
  have hCE : CempE ≤ Cemp := (le_max_left _ _).trans ((le_max_left _ _).trans hCemp)
  have hCI' : CI ν₀ hν0 hν1 bL hbL ≤ Cemp := (le_max_right _ _).trans ((le_max_left _ _).trans hCemp)
  have hC1 : 1 ≤ Cemp := (le_max_right _ _).trans hCemp
  rw [dite_eq_left ⟨hCE, by linarith⟩] at hq₀
  have hq : max (max (qE Cemp hCE) (qL Cemp (by linarith))) 4 ≤ q₀ := by exact_mod_cast hq₀
  have hqE' : qE Cemp hCE ≤ q₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have hqL' : qL Cemp (by linarith) ≤ q₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have hq4 : (4 : ℝ) ≤ q₀ := by exact_mod_cast (le_max_right _ _).trans hq
  obtain ⟨M₀E, hE'⟩ := hqE Cemp hCE q₀ hqE' ν₀ hν0 hν1 bL hbL 1 one_pos 1 le_rfl
  obtain ⟨Cerr, Cfix, hCerr, hCfix, hI'⟩ := hCI ν₀ hν0 hν1 bL hbL Cemp hCI' q₀ hq4
  obtain ⟨M₀I, hI''⟩ := hI' 1 one_pos
  obtain ⟨Cdist, CL, μ₀L, δ, M₁, M₀L, J₀L, -, -, hμ₀L, -, hL'⟩ := hqL Cemp (by linarith) q₀ hqL' ν₀ hν0 hν1
  have hbL0 : 0 < bL := lt_trans (div_pos (by norm_num) hν0) hbL
  have hev := (FirstStep.eventually_big (Cerr := Cerr) (Cg := Cg) (Cfix := Cfix) (Cn := Cn) (J₀L := J₀L) hbL0 hμ₀L hμ₀g
    hcn).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop (max (max M₀E M₀I) M₀L)))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₀, fun M hM c hcl hcd Ω mΩ P ℱ W hW Jm hJm Λ n hΛ hn hlog Es hEs η₁ η₂ hη₁ hη₁' hη₂ hη₂' 𝒢 h𝒢 => ?_⟩
  obtain ⟨⟨h27, h2C, hJ₀L, hμL, hμg, hCg, h16, hexp⟩, hMmax⟩ := hM₀ M hM
  have hME : M₀E ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMmax)
  have hMI : M₀I ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hMmax)
  have hML : M₀L ≤ M := (le_max_right _ _).trans hMmax
  obtain ⟨hL0, hL2, hJ2, hR1, hRν, hRdiag, hR27, hsetup, hn1, hnexp⟩ :=
    FirstStep.numerics_at hν0 hν1 hbL h27 hCfix h2C hJm hn hlog
  have := hW.1
  have hM1' : (1 : ℝ) ≤ M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1'
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ (by exact_mod_cast hn1)
  have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * Jm := QD.Lib.M9TransportShared.gridDiameter_le_six_mul (by linarith) h𝒢
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨ht0, ht01, ht1, ht11⟩ := FirstStep.time_facts hL2 hJm
  have hs : (((timeOf Jm).toNNReal : ℝ≥0) : ℝ) = timeOf Jm := Real.coe_toNNReal _ ht1.le
  have hs₀ : (((timeOf ((M : ℝ) ^ bL)).toNNReal : ℝ≥0) : ℝ) = timeOf ((M : ℝ) ^ bL) := Real.coe_toNNReal _ ht0.le
  have hcl0 : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcl x j)
  -- the four exceptions are at most `1/16`
  have F8 : ((n : ℝ) + M) ^ (-(1 : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have F9 : Real.exp (-(((M : ℝ) ^ bL) ^ (0.00003 : ℝ))) ≤ 1 / 16 := by
    rw [← Real.rpow_mul (by linarith), Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num)
      (by norm_num; linarith [Real.add_one_le_exp ((M : ℝ) ^ (bL * 0.00003))])
  have F7 : Cn * (n : ℝ) ^ 3 * Real.exp (Cn * M - cn * M * (M : ℝ) ^ 2) ≤ 1 / 16 := by
    calc Cn * (n : ℝ) ^ 3 * Real.exp (Cn * M - cn * M * (M : ℝ) ^ 2)
        ≤ Cn * Real.exp M ^ 3 * Real.exp (Cn * M - cn * M * (M : ℝ) ^ 2) := by gcongr
      _ = Cn * Real.exp ((3 + Cn) * M - cn * (M : ℝ) ^ 3) := by
          rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ 1 / 16 := hexp
  have key : ∀ η : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ Jm ^ (-10 : ℝ) →
      P {ω | ¬ StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)} ≤ ENNReal.ofReal (1 / 4) := by
    intro η hηl hηu
    have hη0 : 0 < η := (Real.rpow_pos_of_pos hn0 _).trans_le hηl
    have hηL : η ≤ ((M : ℝ) ^ bL) ^ (-10 : ℝ) := hηu.trans (Real.rpow_le_rpow_of_nonpos hL0 hJm (by norm_num))
    have hη1 : η ≤ 1 := hηu.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    have A1' := hE' M hME Jm hJm n hn hlog Λ hΛ c hcl hcd Ω mΩ P ℱ W hW _ hs
    dsimp only at A1'
    have A1 := A1'.1 ⟨Es, η⟩ (QD.Lib.InitialParams.isInitialParams_singleton (by linarith) hη0.le hηl hηu) hEs
    have A2' := hI'' M hMI n ((Real.rpow_le_rpow hL0.le hJm (by norm_num)).trans hn) hlog Λ hΛ c hcl hcd Ω mΩ P ℱ W hW
      _ hs₀
    dsimp only at A2'
    have A2 := A2'.1 ⟨Es, η⟩ (QD.Lib.InitialParams.isInitialParams_singleton (by linarith) hη0.le hηl hηL) hEs
    have A3 := hL' M hML ((M : ℝ) ^ bL) hJ₀L n hsetup Λ hΛ c hcl hcd Es η hEs (Or.inr ⟨hη0, hηl, hηL⟩)
      (Cerr * (M : ℝ) ^ (-0.49 : ℝ)) (mul_pos hCerr (Real.rpow_pos_of_pos (by linarith) _)) hμL Ω mΩ P ℱ W hW _
      (timeOf Jm).toNNReal hs₀ (by rw [← NNReal.coe_le_coe, hs, hs₀]; exact ht01)
      (by rw [hs]; unfold M7.finalTime; rw [ite_eq_right hη0.ne']; exact ht11)
    dsimp only at A3
    have A4 := hN n Λ hΛ c hcl0 hcd M hM1 Ω mΩ P ℱ W hW (timeOf Jm).toNNReal
      (by rw [← NNReal.coe_pos, hs]; exact ht1) (by rw [hs]; exact ht11) (M : ℝ) (by linarith)
    refine FirstStep.four_union (A1.trans (ENNReal.ofReal_le_ofReal F8)) (A2.trans (ENNReal.ofReal_le_ofReal F8))
      (A3.trans (ENNReal.ofReal_le_ofReal F9)) (A4.trans (ENNReal.ofReal_le_ofReal F7)) ?_
    intro ω n1 n2 n3 n4
    obtain ⟨hIE, hEx⟩ := not_not.1 n1
    obtain ⟨-, hIE₀, hcr⟩ := not_not.1 n2
    rw [hs] at hEx
    rw [hs₀] at hcr
    have hz : (⟨Es, η⟩ : ℂ) ∈ [(⟨Es, η⟩ : ℂ)] := List.mem_singleton_self _
    obtain ⟨-, -, gU₀, hsol₀, -⟩ := id hIE₀
    have hInit : QD.Lib.LongRun.Init (walkMatrix c Λ) Cpr ν₀ Cemp q₀ ((M : ℝ) ^ bL) (Cerr * (M : ℝ) ^ (-0.49 : ℝ)) Es η
        (hermitianBM (walkMatrix c Λ) W (timeOf ((M : ℝ) ^ bL)).toNNReal ω) := by
      unfold QD.Lib.LongRun.Init
      rw [ite_eq_right hη0.ne']
      exact hIE₀
    have hrun := (not_not.1 (not_and.1 n3 hInit)).2
    have hbr₀ : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λ) W (timeOf ((M : ℝ) ^ bL)).toNNReal ω) (walkMatrix c Λ)
        (timeOf ((M : ℝ) ^ bL)).toNNReal Es η (gU₀ ⟨Es, η⟩) := by
      unfold QD.Lib.LongRun.Br
      rw [ite_eq_left hη0, hs₀]
      exact hsol₀ _ hz
    refine FirstStep.strictAt_of_events (L₀ := (M : ℝ) ^ bL) (Cfix := Cfix) (s₀ := timeOf ((M : ℝ) ^ bL)) hIE
      (fun g hg => ⟨(hEx g hg).2.1, (hEx g hg).2.2⟩) (gU₀ ⟨Es, η⟩) (fun x => ((hcr _ (hsol₀ _ hz)).1.2.1 x).1)
      (fun g hg x y => ?_) ((not_not.1 n4).trans hR27) (fun g hd => ?_) hR1
      (Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)) hRν hL0 hRdiag
      (fun x y => QD.Lib.M9TransportShared.profile_nonneg_of (by linarith) (Nat.cast_nonneg _) (by linarith) _ _)
    · have hbr : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
          (timeOf Jm).toNNReal Es η g := by
        unfold QD.Lib.LongRun.Br
        rw [ite_eq_left hη0, hs]
        exact hg
      have := (hrun _ g hbr₀ hbr).diff x y
      rwa [hs, hs₀] at this
    · exact (hG Λ hbox c hcl hcd Jm hJ2 𝒢 hdiam ⟨Es, η⟩ hEs hη0 hη1 g _ ((M : ℝ) ^ (-0.47 : ℝ))
        (Real.rpow_pos_of_pos (by linarith) _) hμg hd).trans (ENNReal.ofReal_le_ofReal hCg)
  exact quarter_lt_inter (key η₁ hη₁ hη₁') (key η₂ hη₂ hη₂') le_rfl

end QD.M9Transport
