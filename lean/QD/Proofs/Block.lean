module

public import QD.Statements.M4.Block
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4FourthparamClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M4.M4RatesClaim
public import QD.Lib.Walk
public import QD.Lib.ColumnWeight
public import QD.Lib.OrbDisplace
public import QD.Proofs.Block.Noise

/-!
# Proof of Lemma 8.20

The test `Y = G'^{[k]}_{xy}/Ξ` is linear in `G'`, so its coefficients are those of (6.5) displaced and divided by `Ξ`.
The damping rate comes from (8.25) and `(log 𝖻)' = -h²/4` or `0`, the drift from (8.12), and the martingale coefficient
from (6.13), the rank-one bound of (6.18), the Cauchy–Schwarz inequality and (8.19) (`QD.Block.noise_core`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Block

open QD.Lib QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma dot_conjTranspose (B : Matrix (Fin M) (Fin M) ℂ) (u u' : Fin M → ℂ) :
    star u ⬝ᵥ (Bᴴ *ᵥ u') = star (star u' ⬝ᵥ (B *ᵥ u)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← Matrix.star_dotProduct_star, star_star]

/-- In either orientation the squared martingale coefficients of a displaced sandwich are those of `G V G` at some pair of
sites and unit vectors. -/
lemma noise_orient {κ : Type*} [Fintype κ] (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (V : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool) (x y : Λ) (u u' : Fin M → ℂ) :
    ∃ x' y' : Λ, ∃ v v' : Fin M → ℂ, (v = u ∧ v' = u' ∨ v = u' ∧ v' = u) ∧
      ∑ ι, ‖star u ⬝ᵥ (block (orbDisplaceNorm γ k (if adj then (-(G * V ι * G))ᴴ else -(G * V ι * G))) x y *ᵥ u')‖ ^ 2 =
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplaceNorm γ k (G * V ι * G)) x' y' *ᵥ v')‖ ^ 2 := by
  cases adj
  · refine ⟨x, y, u, u', Or.inl ⟨rfl, rfl⟩, Finset.sum_congr rfl fun ι _ => ?_⟩
    simp [Lib.OrbDisplace.orbDisplaceNorm_neg, block_neg, Matrix.neg_mulVec]
  · refine ⟨y, x, u', u, Or.inr ⟨rfl, rfl⟩, Finset.sum_congr rfl fun ι _ => ?_⟩
    simp only [ite_true, orbDisplaceNorm_conjTranspose, block_smul, block_conjTranspose, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, dot_conjTranspose,
      norm_star, Lib.OrbDisplace.orbDisplaceNorm_neg, block_neg, Matrix.neg_mulVec, dotProduct_neg]

/-- In either orientation a block of a displaced matrix has the norm of a block of the displacement of the matrix. -/
lemma block_orient (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool) (x y : Λ) :
    ∃ x' y' : Λ, ‖block (orbDisplaceNorm γ k (if adj then Zᴴ else Z)) x y‖ = ‖block (orbDisplaceNorm γ k Z) x' y'‖ := by
  cases adj
  · exact ⟨x, y, rfl⟩
  · refine ⟨y, x, ?_⟩
    simp only [ite_true, orbDisplaceNorm_conjTranspose, block_smul, block_conjTranspose, norm_smul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Matrix.l2_opNorm_conjTranspose]

theorem proof : QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.M4Coefficients.Stmt → QD.M4Columns.Stmt →
    QD.Orbitalbounds.Stmt → QD.M4DriftClaim.Stmt → QD.M4FourthparamClaim.Stmt → QD.M4InputsClaim.Stmt →
    QD.M4RatesClaim.Stmt → QD.Block.Stmt := by
  intro hbr _ _ hcoef hcols horb hdri hfp hinp hrat cstar hcs hcs' a b ha hab hb
  obtain ⟨CI, C0, εI, hCI, hC0, hεI, Hinp⟩ := hinp cstar hcs hcs' a b ha hab hb
  obtain ⟨Cb, hCb, Hbr⟩ := hbr C0 hC0
  obtain ⟨CD, LD, εD, hCD, hLD, hεD, HD⟩ := hdri cstar hcs hcs' a b ha hab hb
  obtain ⟨Cc, hCc, hcoefC, hcoefJ⟩ := hcoef
  choose Cq' hCq'0 HDq using fun q : ℕ => HD (max (Cc q) 28) (lt_max_of_lt_right (by norm_num))
  refine ⟨1, min εI εD, fun q => max (Cq' q) (50 * Cb * Cc q ^ 2), one_pos, lt_min hεI hεD,
    fun q => lt_max_of_lt_left (hCq'0 q), ?_⟩
  intro Cw hCw qpol qstar Cd fo fc
  obtain ⟨Lo, hLo, Horb⟩ := horb cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lf, hLf, Hfp⟩ := hfp cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  refine ⟨max (max LD Lo) Lf, hLD.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro ν₀ hν₀ hν₀' L hL n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
    hbr0 hbr1 cont J qmax further hlen hcont hjump S z R G₀ G hf htf h hJ hdf hd bf bb υ Fams γf ordOf tk tests basic
    ε₂ hε₂ hε₂' m hP1 hbasic hevo _ _ htests F hF k hk adj ori Nf Df x y Ξ DY BY
  have hLD' : LD ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLo' : Lo ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLf' : Lf ≤ L := (le_max_right _ _).trans hL
  have hL2 : 2 ≤ L := hLD.trans hLD'
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 hν₀.le
  have hR0 : 0 < R := by linarith
  have hτη : ∀ t, t ≤ sFin → 0 < 1 - t + η := by
    intro t ht
    rcases hη0.eq_or_lt with h0 | h0
    · have := h5 h0.symm
      linarith
    · linarith
  have hfpos : ∀ t, t ≤ sFin → 0 < hf t := fun t ht => Real.rpow_pos_of_pos (hτη t ht) _
  have hh0 : 0 < h := hfpos s h7
  have hh1 : 1 ≤ h := by
    have : L / 2 ≤ h := hbasic.1.2.1
    linarith
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := h7.trans h4
  have hsη : η = 0 → s < 1 := fun h0 => h7.trans_lt (h5 h0)
  have hn1 : 1 ≤ n := by
    have : h ≤ n := hevo.2.2.2.2.1
    exact_mod_cast hh1.trans this
  -- the inputs at the current time
  have hInp := (Hinp n Λ hΛ c hc hdeg M hM s hs0 hs1 E η hE hη0 hη1 (hτη s h7)).2.2 H' g hH hbr1 ε₂ hε₂
    (hε₂'.trans (min_le_left _ _)) hevo.2.2.1 hevo.2.2.2.1
  have hBr := Hbr cstar hcs hcs' n Λ hn1 hΛ c hc hdeg M hM s G hs0 hs1 hInp.1 hInp.2.1
  have hOrb := Horb ν₀ hν₀ hν₀' L hLo' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g
    hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic htests
  have hCol := hcols.2 cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0
    hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic htests
  have hFp := Hfp ν₀ hν₀ hν₀' L hLf' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g
    hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic.1
  have hRat := hrat cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0 hη1
    s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump
  -- the family and the tested multi-index
  have hFc : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F') := hF
  have hktk : (cont = true → multiIndexAbs k = ordOf F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax) := by
    rcases Bool.eq_false_or_eq_true cont with hct | hct
    · have hk' : multiIndexAbs k = ordOf F := by simpa [tk, hct] using hk
      exact ⟨fun _ => hk', fun h' => absurd (hct.symm.trans h') (by simp)⟩
    · have hk' : qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax := by simpa [tk, hct] using hk
      exact ⟨fun h' => absurd (hct.symm.trans h') (by simp), fun _ => hk'⟩
  have hhtf : cont = false → 1 ≤ h ∧ h ≤ htf s := by
    intro hct
    refine ⟨hh1, ?_⟩
    have hs1' : 0 < 1 - s := by linarith [(hjump hct).2.1]
    simp only [htf, hct, Bool.false_eq_true, ↓reduceIte, h, hf, heightLength]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hB : (∀ j, 1 ≤ γf F s j) ∧ γf F s 0 = 1 ∧ h ≤ γf F s 1 ∧ 1 ≤ ordOf F ∧
      (∀ k' : Fin 3 → ℕ, multiIndexAbs k' ≤ multiIndexAbs k →
        ∑ j₁ ∈ Finset.Iic k', ∑ j₂ ∈ Finset.Iic (k' - j₁), splitCoeff (γf F s) j₁ j₂ (k' - j₁ - j₂) ≤ Cc (ordOf F)) ∧
      (cont = false ∧ qstar < multiIndexAbs k →
        ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
          (if j₁ = k ∨ j₂ = k ∨ k - j₁ - j₂ = k then 0 else splitCoeff (γf F s) j₁ j₂ (k - j₁ - j₂)) ≤
            Cc (ordOf F) * L ^ (-10 : ℤ)) ∧
      (¬ (cont = false ∧ qstar < multiIndexAbs k) → multiIndexAbs k ≤ ordOf F) ∧
      (∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ multiIndexAbs k → multiIndexAbs j ≤ (fun F' : Option (ℕ × ℝ) => match F' with
        | none => if cont = true then qstar else qmax | some F'' => F''.1) F) := by
    rcases hFc with rfl | ⟨hct, F', hF', rfl⟩
    · rcases Bool.eq_false_or_eq_true cont with hct | hct
      · have hc := hcont hct
        have hdf1 : h ≤ hdf s := le_familyLength hc.2.2.2.2.2.2.1 hh0.le
        have e : γf none s = M3.familyDenominators (hdf s) := by simp [γf, hct]
        have hkq : multiIndexAbs k = qstar := hktk.1 hct
        rw [e]
        obtain ⟨g1, g0, gh⟩ := familyDenominators_facts hh1 hdf1
        refine ⟨g1, g0, gh, hc.2.2.2.2.2.1, fun k' hk' => (hcoefC (hdf s) (by linarith) qstar k' (hk'.trans hkq.le)).1,
          fun h' => absurd (h'.1.symm.trans hct) (by simp), fun _ => hkq.le, fun j hj => ?_⟩
        simpa [hct] using hj.trans hkq.le
      · have hj := hjump hct
        obtain ⟨_, hht⟩ := hhtf hct
        have e : γf none s = M3.jumpDenominators L (htf s) qstar := by simp [γf, hct]
        rw [e]
        obtain ⟨g1, g0, gh⟩ := jumpDenominators_facts (qstar := qstar) hL1 hh1 hht
        have hkq := hktk.2 hct
        have hcj := fun k' (hk' : multiIndexAbs k' ≤ qmax) =>
          hcoefJ L hL2 (htf s) (by linarith) qstar qmax hj.2.2.2.2.1 k' hk'
        refine ⟨g1, g0, gh, hj.2.2.2.2.1, fun k' hk' => (hcj k' (hk'.trans hkq.2)).1,
          fun h' => ((hcj k hkq.2).2.2 h'.2).1, fun h' => ?_, fun j hj' => ?_⟩
        · push Not at h'
          exact h' hct
        · simpa [hct] using hj'.trans hkq.2
    · have hc := hcont hct
      have hF2 := hc.2.2.2.2.2.2.2 F' hF'
      have hdf1 : h ≤ M3.familyLength F'.2 M3.furtherLengthExp J (hf s) hJ :=
        le_familyLength (hc.2.2.2.2.2.2.1.trans hF2.2) hh0.le
      have e : γf (some F') s = M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf s) hJ) := rfl
      have hkq : multiIndexAbs k = F'.1 := hktk.1 hct
      rw [e]
      obtain ⟨g1, g0, gh⟩ := familyDenominators_facts hh1 hdf1
      refine ⟨g1, g0, gh, hc.2.2.2.2.2.1.trans hF2.1,
        fun k' hk' => (hcoefC _ (by linarith) F'.1 k' (hk'.trans hkq.le)).1,
        fun h' => absurd (h'.1.symm.trans hct) (by simp), fun _ => hkq.le, fun j hj => hj.trans hkq.le⟩
  obtain ⟨hγ1, hγ0, hγh, hq1, hthree, hmixed, hkq, htop⟩ := hB
  have hmono : ∀ j ≤ k, multiIndexAbs j ≤ multiIndexAbs k := fun j hj => Finset.sum_le_sum fun i _ => hj i
  have hγpos : ∀ t, sIn ≤ t → t ≤ sFin → ∀ j, 0 < γf F t j := fun t ht ht' j =>
    ((hRat sIn sIn le_rfl le_rfl h3.le).2.2.2 F hF j).1 t ht ht'
  have hb0 : ∀ t, t ≤ sFin → 0 < bf t := by
    intro t ht
    rcases Bool.eq_false_or_eq_true cont with hct | hct
    · have hJ0 : 0 < J := by rw [← (hcont hct).1]; exact hL0
      simp only [bf, hct, ↓reduceIte, M4.bCont]
      exact mul_pos (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_pos_of_pos (hfpos t ht) _)
    · simp only [bf, hct, Bool.false_eq_true, ↓reduceIte, M4.bJump]
      exact Real.rpow_pos_of_pos hL0 _
  have hγk : 0 < γf F s (multiIndexAbs k) := hγpos s h6 h7 _
  have hbs : 0 < bb := hb0 s h7
  -- the orbital bounds and the fourth-power parameter
  have hψ := Lib.isUnitVec_single (M := M) ⟨0, hM⟩
  have hmemG : G ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Set.mem_insert _ _
  have hmemGH : Gᴴ ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Set.mem_insert_of_mem _ rfl
  have hO := fun G' (hG' : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ))) x₀ ψ (hψ' : M3.IsUnitVec ψ)
    (j : Fin 3 → ℕ) (hj : multiIndexAbs j ≤ multiIndexAbs k) => hOrb.1 F hF G' hG' x₀ ψ hψ' j (htop j hj)
  have hυf : υ * (if cont = true then M4.fCont h else M4.fJump L) ≤ 1 :=
    (hO G hmemG x _ hψ 0 (Nat.zero_le _)).2.2.1
  have hfF1 : 1 ≤ (if cont = true then M4.fCont h else M4.fJump L) := by
    split_ifs
    · exact Real.one_le_rpow hh1 (by positivity)
    · exact Real.one_le_rpow hL1 (by positivity)
  have hυ0 : 0 < υ := by
    change 0 < if cont = true then M4.upsilonCont R hd h else M4.upsilonJump L
    split_ifs with hct
    · have hd0 : 0 < hd := lt_of_lt_of_le hh0 (le_familyLength (hcont hct).2.2.2.2.2.2.1 hh0.le)
      exact mul_pos (mul_pos (pow_pos hR0 2) (Real.rpow_pos_of_pos hd0 _)) (inv_pos.2 hh0)
    · exact Real.rpow_pos_of_pos hL0 _
  have hυ1 : υ ≤ 1 := le_trans (le_mul_of_one_le_right hυ0.le hfF1) hυf
  have hυb : υ ≤ bb := hFp.2.1
  have hFP : M3.FourthPowerHyp υ h G := fun G' hG' x₀ ψ hψ' => (hO G' hG' x₀ ψ hψ' 0 (Nat.zero_le _)).2.1
  refine ⟨fun t ht ht' => mul_pos (hγpos t ht ht' _) (hb0 t ht'), ?_, ?_, ?_⟩
  · -- the damping rate
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hR := hRat t₁ t₂ ht₁ ht₁₂ ht₂
    have hγR := (hR.2.2.2 F hF (multiIndexAbs k)).2
    have hξ : ∀ t, sIn ≤ t → t ≤ sFin →
        Real.log (Ξ t) = Real.log (γf F t (multiIndexAbs k)) + Real.log (bf t) :=
      fun t ht ht' => Real.log_mul (hγpos t ht ht' _).ne' (hb0 t ht').ne'
    rw [hξ t₂ (ht₁.trans ht₁₂) ht₂, hξ t₁ ht₁ (ht₁₂.trans ht₂)]
    rcases Bool.eq_false_or_eq_true cont with hct | hct
    · have hint : IntervalIntegrable (fun t => hf t ^ 2) MeasureTheory.volume t₁ t₂ := by
        have h8 := ((hR.2.2.1 hct F hF 1 le_rfl).1.1).const_mul (8 / 3)
        have e : (fun t => 8 / 3 * (3 / 8 * hf t ^ 2)) = fun t => hf t ^ 2 := by
          funext t
          ring
        rwa [e] at h8
      have hlogb : ∀ t, t ≤ sFin → Real.log (bf t) = Real.log (J ^ (1 / 10 ^ 4 : ℝ)) - 1 / 2 * Real.log (hf t) := by
        intro t ht
        have hJ0 : 0 < J := by rw [← (hcont hct).1]; exact hL0
        simp only [bf, hct, ↓reduceIte, M4.bCont]
        rw [Real.log_mul (Real.rpow_pos_of_pos hJ0 _).ne' (Real.rpow_pos_of_pos (hfpos t ht) _).ne',
          Real.log_rpow (hfpos t ht)]
        ring
      have hγ2 : (3 / 8 * (multiIndexAbs k : ℝ)) * ∫ t in t₁..t₂, hf t ^ 2 ≤
          Real.log (γf F t₂ (multiIndexAbs k)) - Real.log (γf F t₁ (multiIndexAbs k)) := by
        have e : ∫ t in t₁..t₂, 3 / 8 * (multiIndexAbs k : ℝ) * hf t ^ 2 =
            ∫ t in t₁..t₂, 3 / 8 * (multiIndexAbs k : ℝ) * htf t ^ 2 :=
          intervalIntegral.integral_congr fun t _ => by simp [htf, hct]
        rw [← intervalIntegral.integral_const_mul, e]
        exact hγR.2
      have hh2 : Real.log (hf t₂) - Real.log (hf t₁) = (∫ t in t₁..t₂, hf t ^ 2) / 2 := by
        rw [← intervalIntegral.integral_div]
        exact hR.1
      simp only [hct, ↓reduceIte]
      refine ⟨hint.const_mul _, ?_⟩
      rw [intervalIntegral.integral_const_mul, hlogb t₂ ht₂, hlogb t₁ (ht₁₂.trans ht₂)]
      linarith
    · have hγ2 : ∫ t in t₁..t₂, 3 / 8 * (multiIndexAbs k : ℝ) * htf t ^ 2 ≤
          Real.log (γf F t₂ (multiIndexAbs k)) - Real.log (γf F t₁ (multiIndexAbs k)) := hγR.2
      have hnn : 0 ≤ ∫ t in t₁..t₂, 3 / 8 * (multiIndexAbs k : ℝ) * htf t ^ 2 :=
        intervalIntegral.integral_nonneg ht₁₂ fun t _ => by positivity
      have hbe : bf t₂ = bf t₁ := by simp [bf, hct]
      simp only [hct, Bool.false_eq_true, ↓reduceIte, intervalIntegral.integral_zero, hbe]
      exact ⟨intervalIntegrable_const, by linarith⟩
  · -- the drift
    have hscal : ((((γf F s (multiIndexAbs k) * bb : ℝ) : ℂ))⁻¹ * ((γf F s (multiIndexAbs k) : ℝ) : ℂ)) =
        ((bb⁻¹ : ℝ) : ℂ) := by
      have hγc : ((γf F s (multiIndexAbs k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγk.ne'
      have hbc : ((bb : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hbs.ne'
      push_cast
      field_simp
    obtain ⟨x', y', hxy⟩ := block_orient (γf F s) k (resolventDrift S s G) adj x y
    have eDY : ‖DY‖ = bb⁻¹ * ‖block (orbDisplaceNorm (γf F s) k (resolventDrift S s G)) x' y'‖ := by
      simp only [DY, Df, ori, Ξ]
      rw [orbDisplace_eq_smul (γf F s) k hγk.ne', block_smul, smul_smul, norm_smul, hxy, hscal, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hbs.le)]
    have hdisp : M3.DisplacedHyp (max (Cc (ordOf F)) 28) R (if cont = true then M4.fCont h else M4.fJump L) υ h
        (γf F s) (multiIndexAbs k) G := by
      refine ⟨⟨hγpos s h6 h7, hγ0⟩, fun _ => hγh, fun k' hk' => (hthree k' hk').trans (le_max_left _ _), hfF1, hυf,
        fun G' hG' j hj => ⟨?_, fun x₀ => ?_⟩⟩
      · have h8 := (hO G' hG' x _ hψ j hj).2.2.2.1
        have hR4 : R ≤ R ^ 4 := le_self_pow₀ hR1 (by norm_num)
        refine h8.trans ?_
        have hC : (28 : ℝ) ≤ max (Cc (ordOf F)) 28 := le_max_right _ _
        have hfh : 0 ≤ (if cont = true then M4.fCont h else M4.fJump L) * h ^ 2 := by
          have := hfF1
          positivity
        calc 28 * R * (if cont = true then M4.fCont h else M4.fJump L) * h ^ 2
            = 28 * R * ((if cont = true then M4.fCont h else M4.fJump L) * h ^ 2) := by ring
          _ ≤ max (Cc (ordOf F)) 28 * R ^ 4 * ((if cont = true then M4.fCont h else M4.fJump L) * h ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC hR4 hR0.le (by positivity)) hfh
          _ = _ := by ring
      · have h8 := (hO G' hG' x₀ _ hψ j hj).2.2.2.2
        refine h8.trans ?_
        have hR4 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
        have hC : (5 : ℝ) ≤ max (Cc (ordOf F)) 28 := (by norm_num : (5 : ℝ) ≤ 28).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC hR4 (by positivity) (by positivity)) hh0.le
    have hDq := HDq (ordOf F) ν₀ hν₀ hν₀' L hLD' ε₂ hε₂ (hε₂'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM E η hE
      hη0 hη1 s₀ s h1 (h2.trans h6) hs1 hsη H₀ H' g₀ g hH0 hH hbr0 hbr1 υ hυ0 hυ1 hbasic.1 hevo.1 hevo.2.1
      hevo.2.2.1 hevo.2.2.2.1 _ (γf F s) (multiIndexAbs k) hdisp hFP G hmemG
    have hW : ‖block (orbDisplaceNorm (γf F s) k (resolventDrift S s G)) x' y'‖ ≤
        Cq' (ordOf F) * R ^ 200 * υ * h ^ 2 := by
      rw [QD.Lib.resolventDrift_eq]
      exact (hDq.2.2 k le_rfl).2.2 x' y'
    change ‖DY‖ ≤ max (Cq' (ordOf F)) (50 * Cb * Cc (ordOf F) ^ 2) * R ^ 200 * (υ / bb) * h ^ 2
    rw [eDY]
    calc bb⁻¹ * ‖block (orbDisplaceNorm (γf F s) k (resolventDrift S s G)) x' y'‖
        ≤ bb⁻¹ * (Cq' (ordOf F) * R ^ 200 * υ * h ^ 2) := mul_le_mul_of_nonneg_left hW (inv_nonneg.2 hbs.le)
      _ = Cq' (ordOf F) * R ^ 200 * (υ / bb) * h ^ 2 := by ring
      _ ≤ _ := by
        have : 0 ≤ R ^ 200 * (υ / bb) * h ^ 2 := by positivity
        nlinarith [le_max_left (Cq' (ordOf F)) (50 * Cb * Cc (ordOf F) ^ 2)]
  · -- the martingale coefficients
    intro u u' hu hu'
    set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S s G (direction S ι) with hV
    have hscal : ((((γf F s (multiIndexAbs k) * bb : ℝ) : ℂ))⁻¹ * ((γf F s (multiIndexAbs k) : ℝ) : ℂ)) =
        ((bb⁻¹ : ℝ) : ℂ) := by
      have hγc : ((γf F s (multiIndexAbs k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγk.ne'
      have hbc : ((bb : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hbs.ne'
      push_cast
      field_simp
    have eBY : ∀ ι, star u ⬝ᵥ (BY ι *ᵥ u') = ((bb⁻¹ : ℝ) : ℂ) * (star u ⬝ᵥ (block (orbDisplaceNorm (γf F s) k
        (if adj = true then (-(G * V ι * G))ᴴ else -(G * V ι * G))) x y *ᵥ u')) := by
      intro ι
      simp only [BY, Nf, ori, Ξ, resolventNoise, hV]
      rw [orbDisplace_eq_smul (γf F s) k hγk.ne', block_smul, smul_smul, hscal, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    obtain ⟨x', y', v, v', hvv, heq⟩ := noise_orient (γf F s) k G V adj x y u u'
    have hv : M3.IsUnitVec v ∧ M3.IsUnitVec v' := by
      rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hu'⟩
      · exact ⟨hu', hu⟩
    have hLHS : ∑ ι, ‖star u ⬝ᵥ (BY ι *ᵥ u')‖ ^ 2 =
        bb⁻¹ ^ 2 * ∑ ι, ‖star v ⬝ᵥ (block (orbDisplaceNorm (γf F s) k (G * V ι * G)) x' y' *ᵥ v')‖ ^ 2 := by
      rw [← heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [eBY, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hbs.le)]
    -- the inputs of `noise_core`
    have hden : IsDenominatorSeq (γf F s) := ⟨hγpos s h6 h7, hγ0⟩
    have hbrk : ∀ (j : Fin 3 → ℕ) (w w' : Λ × Fin M → ℂ),
        ∑ ι, ‖(Matrix.vecMulVec w w' * orbDisplaceNorm (γf F s) j (V ι)).trace‖ ^ 2 ≤
          Cb * ((γf F s) (multiIndexAbs j) ^ 2)⁻¹ * (M : ℝ)⁻¹ *
            ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec w w') y x) ^ 2 :=
      fun j w w' => (hBr.1 (γf F s) hden j Finset.univ).2.1 w w'
    set θ : (Fin 3 → ℕ) → ℝ := fun j => M4.thetaIndex (ordOf F) j with hθdef
    have hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1 := fun j => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hcol : ∀ j ≤ k, √(∑ z, M3.columnWeight (orbDisplaceNorm (γf F s) j G) y' v' z ^ 2) ≤
        5 * R ^ 2 * h * (υ ^ (1 - θ j) * bb ^ θ j) := by
      intro j hj
      have h8 : √(∑ z, M3.columnWeight (orbDisplaceNorm (γf F s) j G) y' v' z ^ 2) ≤
          5 * R ^ 2 * h * υ ^ (1 - θ j) * bb ^ θ j := (hCol F hF G hmemG y' v' hv.2 j (htop j (hmono j hj))).2.2
      exact h8.trans_eq (by ring)
    have hcol' : ∀ j ≤ k, √(∑ z, M3.columnWeight (orbDisplaceNorm (γf F s) j G)ᴴ x' v z ^ 2) ≤
        5 * R ^ 2 * h * (υ ^ (1 - θ j) * bb ^ θ j) := by
      intro j hj
      have e : ∀ z, M3.columnWeight (orbDisplaceNorm (γf F s) j G)ᴴ x' v z =
          M3.columnWeight (orbDisplaceNorm (γf F s) j Gᴴ) x' v z := by
        intro z
        rw [orbDisplaceNorm_conjTranspose, columnWeight_smul]
        simp
      simp only [e]
      have h8 : √(∑ z, M3.columnWeight (orbDisplaceNorm (γf F s) j Gᴴ) x' v z ^ 2) ≤
          5 * R ^ 2 * h * υ ^ (1 - θ j) * bb ^ θ j := (hCol F hF Gᴴ hmemGH x' v hv.1 j (htop j (hmono j hj))).2.2
      exact h8.trans_eq (by ring)
    have hsymm : ∀ x y, S x y = S y x := fun x y => Lib.Walk.walkMatrix_symm x y
    have hnn : ∀ x y, 0 ≤ S x y := fun x y => Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg x y
    have hrow : ∀ x, ∑ y, S x y = 1 := fun x => Lib.Walk.walkMatrix_row_sum x
    have hcore := noise_core hγ1 S hsymm hnn hrow V hCb.le hbrk G k x' y' v v' θ hθ hυ0 hυb hcol hcol'
      (ε := L ^ (-10 : ℤ)) (hthree k le_rfl)
    have hθ0 : θ 0 = 0 := by simp [hθdef, M4.thetaIndex, multiIndexAbs]
    have hq0 : (0 : ℝ) < ordOf F := by exact_mod_cast hq1
    set Cqv := max (Cq' (ordOf F)) (50 * Cb * Cc (ordOf F) ^ 2) with hCqv
    have hCqv50 : 50 * Cb * Cc (ordOf F) ^ 2 ≤ Cqv := le_max_right _ _
    set P : ℝ := (M : ℝ)⁻¹ * R ^ 4 * h ^ 2 with hP
    have hP0 : 0 ≤ P := by positivity
    have hw0 : 0 ≤ υ / bb := by positivity
    have hCb0 : 0 ≤ Cb * Cc (ordOf F) ^ 2 := by positivity
    change ∑ ι, ‖star u ⬝ᵥ (BY ι *ᵥ u')‖ ^ 2 ≤ Cqv * (M : ℝ)⁻¹ * R ^ 4 * h ^ 2 *
      (υ / bb + if cont = false ∧ qstar < multiIndexAbs k then L ^ (-20 : ℤ) else 0)
    rw [hLHS]
    by_cases hcase : cont = false ∧ qstar < multiIndexAbs k
    · -- with jumps beyond `q_*`: the pure splits and the mixed ones
      have hpure : ∀ t ∈ splits k, IsPure k t → θ (k - t.1 - t.2) + θ t.1 ≤ 1 := by
        intro t ht hpt
        simp only [splits, Finset.mem_sigma, Finset.mem_Iic] at ht
        have hz : t.1 = 0 ∨ k - t.1 - t.2 = 0 := by
          rcases hpt with h' | h' | h'
          · right
            rw [h', tsub_self, zero_tsub]
          · left
            funext i
            have h1' := ht.1 i
            have h2' := ht.2 i
            have h3' := congrFun h' i
            simp only [Pi.sub_apply, Pi.zero_apply] at h1' h2' h3' ⊢
            omega
          · left
            funext i
            have h1' := ht.1 i
            have h3' := congrFun h' i
            simp only [Pi.sub_apply, Pi.zero_apply] at h1' h3' ⊢
            omega
        rcases hz with hz | hz
        · rw [hz, hθ0, add_zero]
          exact (hθ _).2
        · rw [hz, hθ0, zero_add]
          exact (hθ _).2
      have hQ := hcore.2 hpure (hmixed hcase)
      have e20 : (L ^ (-10 : ℤ)) ^ 2 = L ^ (-20 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul]
        norm_num
      simp only [hcase, and_self, ↓reduceIte]
      have hL20 : 0 ≤ L ^ (-20 : ℤ) := by positivity
      calc bb⁻¹ ^ 2 * ∑ ι, ‖star v ⬝ᵥ (block (orbDisplaceNorm (γf F s) k (G * V ι * G)) x' y' *ᵥ v')‖ ^ 2
          ≤ bb⁻¹ ^ 2 * (2 * (Cc (ordOf F) ^ 2 * (Cb * (M : ℝ)⁻¹ * (5 * R ^ 2 * h) ^ 2 * (υ * bb))) +
              2 * ((Cc (ordOf F) * L ^ (-10 : ℤ)) ^ 2 * (Cb * (M : ℝ)⁻¹ * (5 * R ^ 2 * h) ^ 2 * bb ^ 2))) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = 50 * Cb * Cc (ordOf F) ^ 2 * P * (υ / bb + L ^ (-20 : ℤ)) := by
            rw [hP, ← e20]
            field_simp
            ring
        _ ≤ Cqv * P * (υ / bb + L ^ (-20 : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCqv50 hP0) (by positivity)
        _ = _ := by rw [hP]; ring
    · -- all splits have `ϑ_{k₁} + ϑ_{k₃} ≤ 1`
      have hkq' := hkq hcase
      have hall : ∀ t ∈ splits k, θ (k - t.1 - t.2) + θ t.1 ≤ 1 := by
        intro t ht
        simp only [splits, Finset.mem_sigma, Finset.mem_Iic] at ht
        have hadd : multiIndexAbs (k - t.1 - t.2) + multiIndexAbs t.1 ≤ multiIndexAbs k := by
          unfold multiIndexAbs
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1' := ht.1 i
          have h2' := ht.2 i
          simp only [Pi.sub_apply] at h1' h2' ⊢
          omega
        have hadd' : (multiIndexAbs (k - t.1 - t.2) : ℝ) + multiIndexAbs t.1 ≤ ordOf F := by
          exact_mod_cast hadd.trans hkq'
        calc θ (k - t.1 - t.2) + θ t.1
            ≤ (multiIndexAbs (k - t.1 - t.2) : ℝ) / ordOf F + (multiIndexAbs t.1 : ℝ) / ordOf F :=
              add_le_add (min_le_left _ _) (min_le_left _ _)
          _ ≤ 1 := by
              rw [← add_div, div_le_one hq0]
              exact hadd'
      have hQ := hcore.1 hall
      simp only [hcase, ↓reduceIte, add_zero]
      calc bb⁻¹ ^ 2 * ∑ ι, ‖star v ⬝ᵥ (block (orbDisplaceNorm (γf F s) k (G * V ι * G)) x' y' *ᵥ v')‖ ^ 2
          ≤ bb⁻¹ ^ 2 * (Cc (ordOf F) ^ 2 * (Cb * (M : ℝ)⁻¹ * (5 * R ^ 2 * h) ^ 2 * (υ * bb))) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = 25 * Cb * Cc (ordOf F) ^ 2 * P * (υ / bb) := by
            rw [hP]
            field_simp
            ring
        _ ≤ 50 * Cb * Cc (ordOf F) ^ 2 * P * (υ / bb) := by
            have hX : 0 ≤ Cb * Cc (ordOf F) ^ 2 * P * (υ / bb) := mul_nonneg (mul_nonneg hCb0 hP0) hw0
            have e1 : 25 * Cb * Cc (ordOf F) ^ 2 * P * (υ / bb) = 25 * (Cb * Cc (ordOf F) ^ 2 * P * (υ / bb)) := by
              ring
            have e2 : 50 * Cb * Cc (ordOf F) ^ 2 * P * (υ / bb) = 50 * (Cb * Cc (ordOf F) ^ 2 * P * (υ / bb)) := by
              ring
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_right (by norm_num) hX
        _ ≤ Cqv * P * (υ / bb) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCqv50 hP0) hw0
        _ = _ := by rw [hP]; ring

end QD.Block
