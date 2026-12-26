module

public import QD.Statements.M4.Column
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M3.M3Drift
public import QD.Statements.M3.M3Separated
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Fourth
public import QD.Statements.M4.Ward
public import QD.Statements.M4.Weighted
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4PsiClaim
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4FourthparamClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M4.M4RatesClaim
public import QD.Statements.M4.M4SeparatedClaim
public import QD.Statements.M4.M4WjClaim
public import QD.Statements.Background.ItoFormula
public import QD.Proofs.Column.Step2
public import QD.Proofs.Column.Step3
public import QD.Proofs.Column.Splits
public import QD.Proofs.Column.Force
public import QD.Proofs.Column.Mart
public import QD.Proofs.Column.Linear
public import QD.Proofs.Column.Weights
public import QD.Proofs.Column.Assemble
public import QD.Proofs.Column.Core

/-!
# Proof of `QD.Column.Stmt` (Lemma 8.19)

The forcing is bounded by (6.18) and split over the three factors of (6.13) (Minkowski); the pure
splits by `M4PsiClaim`, the mixed ones at the base order by the cut of Step 2 and by (8.11) / `M4WjClaim` in Step 3; then
the
linear term and the martingale.
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

/-- The largest order tested by a family: `q` for the continuation, `q_max` with jumps. -/
def topOrd (cont : Bool) (qstar qmax : ℕ) : Option (ℕ × ℝ) → ℕ
  | none => if cont then qstar else qmax
  | some F => F.1

/-- For the continuation the largest tested order is the order of the family. -/
lemma topOrd_cont (qstar qmax : ℕ) (F : Option (ℕ × ℝ)) : topOrd true qstar qmax F =
    (match F with
      | none => qstar
      | some F' => F'.1) := by
  cases F <;> rfl

theorem proof : QD.M2Bracket.Stmt → QD.M3Drift.Stmt → QD.M3Separated.Stmt → QD.M4Coefficients.Stmt → QD.M4Columns.Stmt →
    QD.Fourth.Stmt → QD.Ward.Stmt → QD.Weighted.Stmt → QD.Orbitalbounds.Stmt → QD.M4PsiClaim.Stmt →
    QD.M4BasicconsClaim.Stmt → QD.M4DriftClaim.Stmt → QD.M4FourthparamClaim.Stmt → QD.M4InputsClaim.Stmt →
    QD.M4RatesClaim.Stmt → QD.M4SeparatedClaim.Stmt → QD.M4WjClaim.Stmt → QD.ItoFormula.Stmt → QD.Column.Stmt := by
  intro hbr _ _ hco hcols _ _ _ horb hpsi hbas hdri hfp hinp hrat hsep hwj _ cstar hcs hcs' a b ha hab hb
  obtain ⟨CI, C0, εI, -, hC0, hεI, Hinp⟩ := hinp cstar hcs hcs' a b ha hab hb
  obtain ⟨CB, hCB, Hbr⟩ := hbr C0 hC0
  obtain ⟨Cco, hCco, hco3, hcoj⟩ := hco
  obtain ⟨Csep, hCsep, Hsep⟩ := hsep cstar hcs hcs' a b ha hab hb
  obtain ⟨CD, LD, εD, -, hLD, hεD, HD⟩ := hdri cstar hcs hcs' a b ha hab hb
  set qc : ℕ → ℝ := fun q => max (Cco q) 28 with hqc
  have hqc0 : ∀ q, 0 < qc q := fun q => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  choose CqD hCqD HD' using fun q => HD (qc q) (hqc0 q)
  set Kq : ℕ → ℝ := fun q => max (Cco q) (3 ^ q) with hKq
  have hKq0 : ∀ q, 0 < Kq q := fun q => lt_of_lt_of_le (hCco q) (le_max_left _ _)
  set Cq : ℕ → ℝ := fun q => 2 * CqD q + 2800 * CB * Kq q ^ 2 with hCqdef
  have hCq0 : ∀ q, 0 < Cq q := fun q => by
    have h1 := hCqD q
    have h2 := hKq0 q
    positivity
  refine ⟨2500 * CB, min εI εD, Cq, by positivity, lt_min hεI hεD, hCq0, ?_⟩
  intro Cw hCw
  refine ⟨fun q => max 1 (2 * 9 ^ q * mixedConst Csep Cw q), ?_⟩
  intro qpol qstar Cd fo fc
  obtain ⟨Lo, -, Horb⟩ := horb cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lp, -, Hpsi⟩ := hpsi cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lf, -, Hfp⟩ := hfp cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lw, -, Hwj⟩ := hwj cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  set Ks : ℝ := Kq qstar + (fo.map Kq).sum with hKs
  have hKsum : 0 ≤ (fo.map Kq).sum := List.sum_nonneg fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact (hKq0 q).le
  have hKs0 : 0 < Ks := by
    have := hKq0 qstar
    positivity
  set T1 : ℝ := (24 * Ks * (1 + Cw)) ^ 2 with hT1
  set T2 : ℝ := (36 * 9 ^ qstar) ^ (10 ^ 8 : ℝ) with hT2
  refine ⟨max (max (max LD Lo) (max Lp Lf)) (max Lw (max T1 T2)),
    hLD.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro ν₀ hν₀ hν₀' L hL n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
    hbr0 hbr1 cont J qmax further hlen hcont hjump S z R G₀ G hf htf h ht hJ hdf hd bf ff bb fF υ Fams γf ordOf cOf tk W U
    tests basic ε₂ hε₂ hε₂' m hPP hbasic hevo hmom hO11 htests F hF k htk hCd0 adj ori G' Nf Df x₀ ψ hψ Ξ DΦ itoDrift
    itoBracket
  have hLD' : LD ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hLo' : Lo ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hLp' : Lp ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hLf' : Lf ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hLw' : Lw ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hT1' : T1 ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hT2' : T2 ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL2 : 2 ≤ L := hLD.trans hLD'
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 hν₀.le
  have hR0 : 0 < R := by linarith
  have hhpos : ∀ t, sIn ≤ t → t ≤ sFin → 0 < 1 - t + η := by
    intro t _ ht
    rcases hη0.eq_or_lt with h0 | h0
    · have := h5 h0.symm
      linarith
    · linarith
  have hfpos : ∀ t, sIn ≤ t → t ≤ sFin → 0 < hf t := fun t ht ht' => Real.rpow_pos_of_pos (hhpos t ht ht') _
  have hh0 : 0 < h := hfpos s h6 h7
  have hhL : L / 2 ≤ h := hbasic.1.2.1
  have hh1 : 1 ≤ h := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := h7.trans h4
  have hsη : η = 0 → s < 1 := fun h0 => h7.trans_lt (h5 h0)
  have hhn : h ≤ n := hevo.2.2.2.2.1
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := hh0.trans_le hhn
    exact_mod_cast this
  have hht : h ≤ ht := by
    change h ≤ if cont then heightLength (1 - s) η else heightLength (1 - s) 0
    cases hct : cont
    · have hsF : sFin < 1 := (hjump hct).2.1
      have h8 : 0 < 1 - s := by linarith
      change (1 - s + η) ^ (-(1 / 2 : ℝ)) ≤ (1 - s + 0) ^ (-(1 / 2 : ℝ))
      rw [add_zero]
      exact Real.rpow_le_rpow_of_nonpos h8 (by linarith) (by norm_num)
    · exact le_rfl
  have hhtc : cont = true → ht = h := fun hct => by
    change (if cont then h else heightLength (1 - s) 0) = h
    rw [ite_eq_left hct]
  have hht0 : 0 < ht := hh0.trans_le hht
  -- the orientation
  have hGH : G' = G ∨ G' = Gᴴ := by
    cases adj
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem : ∀ Z, Z = G ∨ Z = Gᴴ → Z ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := fun Z hZ => by
    simpa using hZ
  have hG' := hmem G' hGH
  -- the basic consequences
  have hB := hbas cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0 hη1
    s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic.1
  have hWlo : ∀ x, R⁻¹ ≤ W x := fun x => (hB x).2.2.1
  have hWhi : ∀ x, W x ≤ R := fun x => (hB x).2.2.2.1
  have hW0 : ∀ x, 0 ≤ W x := fun x => (inv_nonneg.2 hR0.le).trans (hWlo x)
  set gi : Λ → ℝ := fun x => (g₀ x).im with hgi
  have hgi0 : ∀ x, 0 ≤ gi x := fun x => (inv_nonneg.2 hR0.le).trans (hB x).1
  have hU0 : 0 < U x₀ ψ := lt_of_lt_of_le (inv_pos.2 hR0) ((hB x₀).2.2.2.2.1 ψ hψ).1
  have hUlo : R⁻¹ ≤ U x₀ ψ := ((hB x₀).2.2.2.2.1 ψ hψ).1
  -- the walk
  have hSsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  -- the family
  set γ : ℕ → ℝ := γf F s with hγdef
  set q : ℕ := ordOf F with hq
  have hF' : cont = false → F = none := by
    intro hct
    rcases hF with h0 | ⟨h0, -⟩
    · exact h0
    · rw [hct] at h0
      exact absurd h0 (by simp)
  have hJL : cont = true → L = J := fun hct => (hcont hct).1
  have hfam : cont = true → ∃ r : ℝ, h * cOf F ≤ r ∧ 1 ≤ cOf F ∧ γ = (fun j => r ^ j) ∧ hd ≤ r ∧
      (γ, k) ∈ M4.continuationTested J h hJ qstar Cd further ∧ multiIndexAbs k = q ∧ q ∈ qstar :: fo := by
    intro hct
    have htk' : multiIndexAbs k = q := by
      have h8 : tk F k := htk
      simp only [tk, hct, ite_true] at h8
      exact h8
    have hCd1 : 1 ≤ Cd := (hcont hct).2.2.2.2.2.2.1
    have hJ1 : 1 ≤ J := by
      rw [← hJL hct]
      exact hL1
    rcases hF with h0 | ⟨-, F', hF'm, h0⟩
    · subst h0
      have hγ' : γ = M3.familyDenominators (M3.familyLength Cd M3.baseLengthExp J h hJ) := by
        change (if cont then M3.familyDenominators (hdf s) else M3.jumpDenominators L (htf s) qstar) = _
        rw [ite_eq_left hct]
      refine ⟨M3.familyLength Cd M3.baseLengthExp J h hJ, ?_, hCd1, hγ', le_rfl, ?_, htk', List.mem_cons_self ..⟩
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh0.le
      · exact Or.inl ⟨hγ', htk'⟩
    · subst h0
      have hF2 := (hcont hct).2.2.2.2.2.2.2 F' hF'm
      refine ⟨M3.familyLength F'.2 M3.furtherLengthExp J h hJ, ?_, hCd1.trans hF2.2, rfl, ?_, ?_, htk', ?_⟩
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh0.le
      · change h * max Cd (J ^ M3.baseLengthExp * (hJ / h) ^ (1 / 4 : ℝ)) ≤
          h * max F'.2 (J ^ M3.furtherLengthExp * (hJ / h) ^ (1 / 4 : ℝ))
        have hJ0 : 0 ≤ hJ := Real.rpow_nonneg (by
          have h9 : timeOf J ≤ s := (hcont hct).2.1.trans h6
          linarith) _
        refine mul_le_mul_of_nonneg_left (max_le_max hF2.2 (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hJ1 ?_) (Real.rpow_nonneg (div_nonneg hJ0 hh0.le) _))) hh0.le
        norm_num [M3.baseLengthExp, M3.furtherLengthExp]
      · exact Or.inr ⟨F', hF'm, rfl, htk'⟩
      · exact List.mem_cons_of_mem _ (List.of_mem_zip hF'm).1
  have hjfam : cont = false → γ = M3.jumpDenominators L ht qstar ∧ q = qstar ∧ qstar ≤ multiIndexAbs k ∧
      multiIndexAbs k ≤ qmax := by
    intro hct
    have h0 := hF' hct
    have htk' : qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax := by
      have h8 : tk F k := htk
      simp only [tk, hct, Bool.false_eq_true, ite_false] at h8
      exact h8
    refine ⟨?_, ?_, htk'⟩
    · rw [hγdef, h0]
      change (if cont then M3.familyDenominators (hdf s) else M3.jumpDenominators L (htf s) qstar) = _
      rw [ite_eq_right (by simp [hct])]
    · rw [hq, h0]
  have hγ : (∀ j, 1 ≤ γ j) ∧ γ 0 = 1 ∧ ∀ j, 1 ≤ j → h ≤ γ j := by
    cases hct : cont
    · obtain ⟨e, -⟩ := hjfam hct
      obtain ⟨g1, g0, -⟩ := jumpDenominators_facts (qstar := qstar) hL1 hh1 hht
      rw [e]
      refine ⟨g1, g0, fun j hj => ?_⟩
      unfold M3.jumpDenominators
      have ht1 : 1 ≤ ht := hh1.trans hht
      have h8 : h ≤ ht ^ j := hht.trans (le_self_pow₀ ht1 (by omega))
      refine h8.trans ((le_mul_of_one_le_right (pow_nonneg hht0.le _) (Real.one_le_rpow hL1 (by positivity))).trans
        (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hht0.le _) (Real.rpow_nonneg hL0.le _))
          (one_le_pow₀ (by exact_mod_cast j.factorial_pos))))
    · obtain ⟨r, hr, hc1, e, -⟩ := hfam hct
      have hhr : h ≤ r := (le_mul_of_one_le_right hh0.le hc1).trans hr
      obtain ⟨g1, g0, -⟩ := familyDenominators_facts hh1 hhr
      rw [e]
      exact ⟨g1, g0, fun j hj => hhr.trans (le_self_pow₀ (hh1.trans hhr) (by omega))⟩
  have hγpos : ∀ j, 0 < γ j := fun j => lt_of_lt_of_le one_pos (hγ.1 j)
  have hkq : q ≤ multiIndexAbs k := by
    cases hct : cont
    · obtain ⟨-, e, h8, -⟩ := hjfam hct
      omega
    · obtain ⟨r, -, -, -, -, -, e, -⟩ := hfam hct
      omega
  have hqmem : q ∈ qstar :: fo := by
    cases hct : cont
    · rw [(hjfam hct).2.1]
      exact List.mem_cons_self ..
    · obtain ⟨r, -, -, -, -, -, -, e⟩ := hfam hct
      exact e
  have hKqs : Kq q ≤ Ks := by
    rcases List.mem_cons.1 hqmem with e | e
    · rw [e]
      exact le_add_of_nonneg_right hKsum
    · have h8 : Kq q ≤ (fo.map Kq).sum := List.single_le_sum (fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact (hKq0 p).le) _ (List.mem_map_of_mem e)
      exact h8.trans (le_add_of_nonneg_left (hKq0 qstar).le)
  let topq : ℕ := topOrd cont qstar qmax F
  have htopc : cont = true → topq = ordOf F := fun hct => by
    change topOrd cont qstar qmax F = _
    rw [hct, topOrd_cont]
    rfl
  have htopj : cont = false → topq = qmax := fun hct => by
    change topOrd cont qstar qmax F = _
    rw [hF' hct, hct]
    rfl
  have htop : multiIndexAbs k ≤ topq ∧ q ≤ topq := by
    have h8 : multiIndexAbs k ≤ topq := by
      cases hct : cont
      · rw [htopj hct]
        exact (hjfam hct).2.2.2
      · obtain ⟨r, -, -, -, -, -, e, -⟩ := hfam hct
        have e2 : topq = q := htopc hct
        omega
    exact ⟨h8, hkq.trans h8⟩
  -- the current thresholds
  have hυ0 : 0 < υ := by
    change 0 < if cont then M4.upsilonCont R hd h else M4.upsilonJump L
    split_ifs with hct
    · obtain ⟨r, -, -, -, -, -, -, -⟩ := hfam hct
      have hd0 : 0 < hd := mul_pos hh0 (lt_of_lt_of_le one_pos (le_trans (hcont hct).2.2.2.2.2.2.1 (le_max_left _ _)))
      exact mul_pos (mul_pos (pow_pos hR0 2) (Real.rpow_pos_of_pos hd0 _)) (inv_pos.2 hh0)
    · exact Real.rpow_pos_of_pos hL0 _
  have hfF : 1 ≤ fF := by
    change 1 ≤ if cont then M4.fCont h else M4.fJump L
    split_ifs
    · exact Real.one_le_rpow hh1 (by positivity)
    · exact Real.one_le_rpow hL1 (by positivity)
  have hfF0 : 0 < fF := lt_of_lt_of_le one_pos hfF
  have hHfp := Hfp ν₀ hν₀ hν₀' L hLf' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g
    hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic.1
  have hυbb : υ ≤ bb := hHfp.2.1
  have hbb0 : 0 < bb := hυ0.trans_le hυbb
  -- the orbital bounds and the columns
  have horbs := Horb ν₀ hν₀ hν₀' L hLo' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀
    g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic htests
  have horb1 : ∀ Z, Z = G ∨ Z = Gᴴ → ∀ (x : Λ) (φ : Fin M → ℂ), M3.IsUnitVec φ → ∀ j : Fin 3 → ℕ,
      multiIndexAbs j ≤ topq → √(∑ y, M3.columnWeight Z x φ y ^ 2) ≤ υ * h ∧ υ * fF ≤ 1 ∧
        ‖orbDisplaceNorm γ j Z‖ ≤ 28 * R * fF * h ^ 2 ∧
        ‖siteProj M x * orbDisplaceNorm γ j Z‖ + ‖orbDisplaceNorm γ j Z * siteProj M x‖ ≤ 5 * R ^ 2 * h := by
    intro Z hZ x φ hφ j hj
    exact (horbs.1 F hF Z (hmem Z hZ) x φ hφ j hj).2
  have hcolr := hcols.2 cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0
    hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic htests
  have hcol : ∀ (x : Λ) (φ : Fin M → ℂ), M3.IsUnitVec φ → ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ topq →
      ∑ y, W y * M3.columnWeight (orbDisplaceNorm γ j G') x φ y ≤ 6 * R ^ 2 * h ^ 2 * U x φ ∧
      √(∑ y, M3.columnWeight (orbDisplaceNorm γ j G') x φ y ^ 2) ≤
        5 * R ^ 2 * h * υ ^ (1 - M4.thetaIndex q j) * bb ^ M4.thetaIndex q j := by
    intro x φ hφ j hj
    have h8 := hcolr F hF G' hG' x φ hφ j hj
    exact ⟨h8.1, h8.2.2⟩
  have hFP : M3.FourthPowerHyp υ h G := fun Z hZ x φ hφ =>
    (horb1 Z (by simpa using hZ) x φ hφ 0 (by simp [multiIndexAbs])).1
  have hυf : υ * fF ≤ 1 :=
    (horb1 G (Or.inl rfl) x₀ ψ hψ 0 (by simp [multiIndexAbs])).2.1
  have hυ1 : υ ≤ 1 := le_trans (le_mul_of_one_le_right hυ0.le hfF) hυf
  -- the column test at `(x₀, ψ)`
  have htest : ∑ y, W y * M3.columnWeight (orbDisplaceNorm γ k G') x₀ ψ y ≤ h ^ 2 * U x₀ ψ ∧
      (cont = true → ∑ y, M3.columnWeight G' x₀ ψ y ^ 2 ≤ hd * U x₀ ψ ^ 2) := by
    cases hct : cont
    · have h8 : M4.OrbitalTestsAt 1 S g₀ G₀ G h (M4.bJump L) (M4.fJump L) (fun _ => M4.wJump L h) qpol
          (M4.jumpTested L (heightLength (1 - s) 0) qstar qmax) {Λ} := by
        have h9 : tests := htests
        simp only [tests, hct, Bool.false_eq_true, ite_false] at h9
        exact h9
      have hmemT : (γ, k) ∈ M4.jumpTested L (heightLength (1 - s) 0) qstar qmax := by
        obtain ⟨e, -, h9, h10⟩ := hjfam hct
        refine ⟨?_, h9, h10⟩
        have e' : ht = heightLength (1 - s) 0 := by
          change (if cont then h else heightLength (1 - s) 0) = _
          rw [ite_eq_right (by simp [hct])]
        change γ = M3.jumpDenominators L (heightLength (1 - s) 0) qstar
        rw [e, e']
      have h9 := ((h8 G' hG').1 x₀ ψ hψ).2 (γ, k) hmemT
      exact ⟨h9.trans_eq (one_mul _), fun h0 => absurd h0 (by simp)⟩
    · obtain ⟨r, -, -, -, -, hmemT, -, -⟩ := hfam hct
      have h8 : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
        have h9 : tests := htests
        simp only [tests, hct, ite_true] at h9
        exact h9
      have h9 := (h8 G' hG').1 x₀ ψ hψ
      exact ⟨(h9.2 (γ, k) hmemT).trans_eq (one_mul _), fun _ => h9.1.trans_eq (one_mul _)⟩
  have htest' : ∑ y, W y * nsq y (orbDisplaceNorm γ k G' *ᵥ embed x₀ ψ) ≤ h ^ 2 * U x₀ ψ := by
    simpa only [columnWeight_eq_nsq] using htest.1
  -- the noise
  have hhη := hhpos s h6 h7
  obtain ⟨-, -, hinpH⟩ := Hinp n Λ hΛ c hc hdeg M hM s hs0 hs1 E η hE hη0 hη1 hhη
  obtain ⟨hunit, hbound, -⟩ := hinpH H' g hH hbr1 ε₂ hε₂ (hε₂'.trans (min_le_left _ _)) hevo.2.2.1 hevo.2.2.2.1
  have Hbr' := (Hbr cstar hcs hcs' n Λ hn1 hΛ c hc hdeg M hM s G hs0 hs1 hunit hbound).1
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S s G (direction S ι) with hV
  set Wm : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => ori (V ι) with hWm
  have hNf : ∀ ι, Nf ι = -(G' * Wm ι * G') := by
    intro ι
    change ori (-(G * V ι * G)) = -(ori G * ori (V ι) * ori G)
    cases adj
    · rfl
    · change (-(G * V ι * G))ᴴ = -(Gᴴ * (V ι)ᴴ * Gᴴ)
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hbrk : ∀ (j : Fin 3 → ℕ) (u₃ f : Λ × Fin M → ℂ), ∑ ι, ‖f ⬝ᵥ (orbDisplaceNorm γ j (Wm ι) *ᵥ u₃)‖ ^ 2 ≤
      CB * (γ (multiIndexAbs j) ^ 2)⁻¹ / M * ∑ i, (S *ᵥ fun x => nsq x u₃) i.1 * ‖f i‖ ^ 2 := by
    intro j u₃ f
    have h8 := (Hbr' γ ⟨hγpos, hγ.2.1⟩ j Finset.univ).1
    cases adj
    · exact dot_bracket S (fun ι => orbDisplaceNorm γ j (V ι)) (fun ι => orbDisplaceNorm γ j (V ι)) u₃ _ h8
        (Or.inl fun _ => rfl) f
    · have h9 := dot_bracket S (fun ι => orbDisplaceNorm γ j (V ι)) (fun ι => (orbDisplaceNorm γ j (V ι))ᴴ) u₃ _ h8
        (Or.inr fun _ => rfl) f
      refine le_of_eq_of_le (Finset.sum_congr rfl fun ι _ => ?_) h9
      change ‖f ⬝ᵥ (orbDisplaceNorm γ j (V ι)ᴴ *ᵥ u₃)‖ ^ 2 = _
      rw [orbDisplaceNorm_conjTranspose, Matrix.smul_mulVec, dotProduct_smul, norm_smul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
  have hcftot : cont = true ∨ multiIndexAbs k = qstar → ∑ t ∈ splitIdx k, splitWt γ k t = 3 ^ multiIndexAbs k := by
    intro hor
    cases hct : cont
    · have hk : multiIndexAbs k = qstar := by
        rcases hor with h0 | h0
        · rw [hct] at h0
          exact absurd h0 (by simp)
        · exact h0
      refine sum_splitCoeff_pow (r := ht * L ^ (2 / 10 ^ 8 : ℝ)) (mul_pos hht0 (Real.rpow_pos_of_pos hL0 _)) k
        fun j hj => ?_
      rw [(hjfam hct).1]
      have h8 : j - qstar = 0 := by omega
      have h9 : ¬ qstar < j := by omega
      unfold M3.jumpDenominators
      rw [h8, ite_eq_right h9, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero, mul_pow,
        ← Real.rpow_mul_natCast hL0.le]
    · obtain ⟨r, hr, hc1, e, -⟩ := hfam hct
      have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hh0 (lt_of_lt_of_le one_pos hc1)) hr
      exact sum_splitCoeff_pow (r := r) hr0 k fun j _ => by rw [e]
  have hsum3 : cont = false → ∑ t ∈ splitIdx k, splitWt γ k t ≤ Cco qstar ∧ (qstar < multiIndexAbs k →
      ∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t) ≤ Cco qstar * L ^ (-10 : ℤ)) := by
    intro hct
    obtain ⟨e, -, h9, h10⟩ := hjfam hct
    have h8 := hcoj L hL2 ht hht0 qstar qmax (by exact (hjump hct).2.2.2.2.1) k h10
    rw [← e] at h8
    refine ⟨?_, fun hlt => ?_⟩
    · rw [splitIdx, Finset.sum_sigma]
      exact h8.1
    · rw [splitIdx, Finset.sum_sigma]
      exact (h8.2.2 hlt).1
  have htot : ∑ t ∈ splitIdx k, splitWt γ k t ≤ Kq q := by
    cases hct : cont
    · have e := (hjfam hct).2.1
      rcases eq_or_lt_of_le (hjfam hct).2.2.1 with h0 | h0
      · rw [hcftot (Or.inr h0.symm), ← h0, e]
        exact le_max_right _ _
      · rw [e]
        exact (hsum3 hct).1.trans (le_max_left _ _)
    · obtain ⟨r, -, -, -, -, -, e, -⟩ := hfam hct
      rw [hcftot (Or.inl hct), e]
      exact le_max_right _ _
  -- the terms `Ψ(k₁, k₂, k₃)`
  set Cw' : ℝ := if cont = true ∧ 1 - s < η then Cw else 0 with hCw'
  have hCw'0 : 0 ≤ Cw' ∧ Cw' ≤ Cw := by
    rw [hCw']
    split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_rfl, by linarith⟩
  have hsharp : (if cont then M4.SharpCaseCont s η J Cd Cw' n S g₀ else Cw' = 0) := by
    cases hct : cont
    · simp [hCw', hct]
    · simp only [ite_true]
      obtain ⟨⟨hηJ, hemp⟩, hCd⟩ := hPP hct
      by_cases h0 : 1 - s < η
      · have e : Cw' = Cw := by simp [hCw', hct, h0]
        rw [e]
        exact Or.inr ⟨h0, hηJ, hCd, hemp⟩
      · have e : Cw' = 0 := by simp [hCw', h0]
        exact Or.inl ⟨le_of_not_gt h0, e⟩
  have hHpsi := Hpsi ν₀ hν₀ hν₀' L hLp' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀
    g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump Cw' hbasic htests hsharp F hF G' hG' x₀ ψ hψ
  set w : (Fin 3 → ℕ) → ℝ := M4.weightBound Cw' ht h q with hw
  have hPsi : ∀ k₁ k₂ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ ≤ multiIndexAbs k → multiIndexAbs k₃ ≤ multiIndexAbs k →
      M4.psiTerm S g₀ G' x₀ ψ γ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * w k₁ * w k₃ * U x₀ ψ ∧
      M4.psiTerm S g₀ G' x₀ ψ γ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * (6 * R ^ 2 * h ^ 2) * w k₃ * U x₀ ψ := by
    intro k₁ k₂ k₃ e1 e3
    have h8 := hHpsi k₁ k₂ k₃ (e1.trans htop.1) (e3.trans htop.1)
    exact ⟨h8.1, h8.2.1⟩
  have hθ : ∀ j, 0 ≤ M4.thetaIndex q j ∧ M4.thetaIndex q j ≤ 1 := fun j =>
    ⟨le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one, min_le_right _ _⟩
  have hq1 : 1 ≤ q := by
    cases hct : cont
    · rw [(hjfam hct).2.1]
      exact (hjump hct).2.2.2.2.1
    · rcases F with _ | F'
      · have e : q = qstar := rfl
        rw [e]
        exact (hcont hct).2.2.2.2.2.1
      · rcases hF with h0 | ⟨-, F'', hm, h0⟩
        · exact absurd h0 (by simp)
        · have h9 := (hcont hct).2.2.2.2.2.2.2 F'' hm
          have e : q = F''.1 := by
            have h10 := Option.some.inj h0
            rw [← h10]
          rw [e]
          exact (hcont hct).2.2.2.2.2.1.trans h9.1
  have hwle : ∀ j, 0 ≤ w j ∧ w j ≤ 24 * (1 + Cw) * ht ^ 2 := fun j =>
    weightBound_le hCw'0.1 hCw'0.2 hh0 hht q j
  have hwtop : ∀ j : Fin 3 → ℕ, q ≤ multiIndexAbs j → w j ≤ 24 * (1 + Cw) * h ^ 2 := fun j hj =>
    weightBound_top_le hCw'0.2 hq1 j hj
  set P : ℝ := √(U x₀ ψ) with hP
  have hP0 : 0 < P := Real.sqrt_pos.2 hU0
  have hP2 : P ^ 2 = U x₀ ψ := Real.sq_sqrt hU0.le
  have hRL : R ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (hν₀'.trans (by norm_num))
  have hKsL : 24 * Ks * (1 + Cw) ≤ √L := by
    have h8 : 0 ≤ 24 * Ks * (1 + Cw) := mul_nonneg (by positivity) (by linarith)
    rw [Real.le_sqrt h8 hL0.le]
    exact hT1'
  have hKR : 12 * (1 + Cw) * Kq q * R ≤ h := by
    have h8 : 12 * (1 + Cw) * Kq q ≤ √L / 2 := by
      have h9 := mul_le_mul_of_nonneg_left hKqs (show (0 : ℝ) ≤ 12 * (1 + Cw) by linarith)
      linarith only [h9, hKsL]
    refine (mul_le_mul h8 hRL hR0.le (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hL0.le]
    exact hhL
  -- Step 2
  have hstep2 : cont = true → ht = h ∧ multiIndexAbs k = q ∧ ∑ t ∈ splitIdx k, splitWt γ k t = 3 ^ q ∧
      ∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = q → 1 ≤ multiIndexAbs k₁ → 1 ≤ multiIndexAbs k₃ →
        M4.psiTerm S g₀ G' x₀ ψ γ k₁ 0 k₃ ≤ h ^ 4 * U x₀ ψ / 9 ^ q := by
    intro hct
    obtain ⟨r, hr, hc1, eγ, hdr, -, hkq', -⟩ := hfam hct
    have hht' := hhtc hct
    refine ⟨hht', hkq', by rw [hcftot (Or.inl hct), hkq'], fun k₁ k₃ hk13 hk1 hk3 => ?_⟩
    have hhr : h ≤ r := (le_mul_of_one_le_right hh0.le hc1).trans hr
    have hJr : J ≤ 2 * r := by
      rw [← hJL hct]
      linarith
    obtain ⟨⟨-, cw, -, hemp⟩, -⟩ := hPP hct
    have hPsiB : ∀ j₁ j₃ : Fin 3 → ℕ, multiIndexAbs j₁ ≤ topq → multiIndexAbs j₃ ≤ topq →
        M4.psiTerm S g₀ G' x₀ ψ γ j₁ 0 j₃ ≤ (24 * (1 + Cw) * h ^ 2) ^ 2 * U x₀ ψ := by
      intro j₁ j₃ e1 e3
      have h8 : M4.psiTerm S g₀ G' x₀ ψ γ j₁ 0 j₃ ≤
          (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ * w j₁ * w j₃ * U x₀ ψ := (hHpsi j₁ 0 j₃ e1 e3).1
      have e : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by
        simp [multiIndexAbs, hγ.2.1]
      rw [e, one_mul] at h8
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ hU0.le)
      have h10 : ∀ j, w j ≤ 24 * (1 + Cw) * h ^ 2 := fun j => by
        have h11 := (hwle j).2
        rwa [hht'] at h11
      rw [sq]
      exact mul_le_mul (h10 _) (h10 _) (hwle _).1 (mul_nonneg (by linarith) (sq_nonneg _))
    have hbox : ∀ Q Q' : Finset (Fin 3 → ℤ), IsBox Q → IsBox Q' → Q ⊆ Λ → Q' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
        (∀ x ∈ Q, ∀ y ∈ Q', d ≤ (supDist x y : ℝ)) →
        ‖Matrix.diagonal (indicator Q : Λ → ℂ) * twoRes G' G'ᴴ * Matrix.diagonal (indicator Q' : Λ → ℂ)‖ ≤
          Csep * h ^ 2 * (1 + d / h) ^ (-200 : ℤ) := by
      intro Q Q' hQ hQ' hQs hQs' d hd0 hsepQ
      have h8 := Hsep n Λ hΛ c hc hdeg M hM s hs0 hs1 E η hE hη0 hη1 hhη H' g hH hbr1 hhn hevo.2.2.1 (hmom hct)
        Q Q' hQ hQ' hQs hQs' d hd0 hsepQ
      rcases hGH with e | e
      · rw [e]
        exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h8
      · rw [e, Matrix.conjTranspose_conjTranspose, twoRes_swap G Gᴴ]
        exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) h8
    exact psiTerm_mixed_cont (M := M) (q := q) (topq := topq) (r := r) (h := h) (J := J) (Csep := Csep) (Cw := Cw)
      (cw := cw) (Cf := cOf F) (U := U x₀ ψ) hΛ hn1 (fun x j => hcs.le.trans (hc x j)) hdeg g₀ G' x₀ ψ hγ.2.1 eγ hh1
      hc1 hr hJr hCw hCsep hU0 (hCd0 hct) htop.2 hW0 hemp
      ((htest.2 hct).trans (mul_le_mul_of_nonneg_right hdr (sq_nonneg _))) hPsiB hbox k₁ k₃ hk13 hk1 hk3
  -- Step 3
  have hstep3 : cont = false → multiIndexAbs k = qstar → multiIndexAbs k = q ∧
      ∑ t ∈ splitIdx k, splitWt γ k t = 3 ^ q ∧
      ∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = q → 1 ≤ multiIndexAbs k₁ → 1 ≤ multiIndexAbs k₃ →
        M4.psiTerm S g₀ G' x₀ ψ γ k₁ 0 k₃ ≤ ht ^ 2 * h ^ 2 * U x₀ ψ / 9 ^ q := by
    intro hct h0
    have e2 : multiIndexAbs k = q := by rw [(hjfam hct).2.1, h0]
    refine ⟨e2, by rw [hcftot (Or.inr h0), e2], fun k₁ k₃ hk13 hk1 hk3 => ?_⟩
    have e' : ht = heightLength (1 - s) 0 := by
      change (if cont then h else heightLength (1 - s) 0) = _
      rw [ite_eq_right (by simp [hct])]
    have hk1t : multiIndexAbs k₁ ≤ topq := le_trans (by omega) htop.1
    have hk3t : multiIndexAbs k₃ ≤ topq := le_trans (by omega) htop.1
    have hbig : 36 * 9 ^ q ≤ L ^ (1 / 10 ^ 8 : ℝ) := by
      have h9 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hT2' (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
      rw [← Real.rpow_mul (by positivity)] at h9
      have e : (10 ^ 8 : ℝ) * (1 / 10 ^ 8) = 1 := by norm_num
      rw [e, Real.rpow_one] at h9
      rwa [(hjfam hct).2.1]
    have hR4 : R ^ 4 ≤ L ^ (1 / 10 ^ 8 : ℝ) := by
      have e : R ^ 4 = L ^ (ν₀ * (4 : ℕ)) := by
        rw [Real.rpow_mul_natCast hL0.le]
        rfl
      rw [e]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast
      linarith only [hν₀']
    have hC0' : (if cont then M4.SharpCaseCont s η J Cd 0 n S g₀ else (0 : ℝ) = 0) := by simp [hct]
    have horb3 := horbs.2 0 hC0' F hF G' hG' x₀ ψ hψ k₃ (show multiIndexAbs k₃ ≤ q by omega)
    rw [add_zero, mul_one] at horb3
    have hHwj := Hwj ν₀ hν₀ hν₀' L hLw' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H'
      g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump Cw' hbasic htests hsharp F hF k₁ hk1t
    exact psiTerm_mixed_jump (M := M) (q := q) hSsymm hSnn g₀ G' x₀ ψ hγ.2.1 hU0 hh0 hht0 hL0 hR0
      (by omega) hbig hR4 k₁ k₃ (by omega) (fun hcase y => by
        have h8 := hO11 hct (by rw [← e']; exact hcase) k₁ (by omega) (by have := (hjfam hct).2.1; omega) y
        rw [← e', ← (hjfam hct).1, ← (hjfam hct).2.1] at h8
        refine le_trans (Finset.sum_le_sum fun x _ => ?_) h8
        exact mul_le_mul_of_nonneg_left (blockSq_le_re_add G G' hGH x y)
          (mul_nonneg (hW0 _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))) horb3 (fun y => by
        refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hHwj y adj).2
        have h12 : blockSq G' x y = (if adj then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re := by
          have h13 : blockSq G' x y = (twoRes G' G'ᴴ x y).re := by
              rw [twoRes_conjTranspose, Complex.ofReal_re]
              rfl
          rw [h13]
          cases adj
          · rfl
          · change (twoRes Gᴴ Gᴴᴴ x y).re = _
            rw [Matrix.conjTranspose_conjTranspose, twoRes_swap G Gᴴ]
            rfl
        rw [h12, mul_right_comm]
        rfl) (hcol x₀ ψ hψ k₃ hk3t).1
  -- the forcing
  have hforce := sum_forcing_colT_le S hSnn g₀ hW0 G' Wm Nf hNf hγpos hγ.2.1 hCB hbrk x₀ ψ k (h := h) (ht := ht)
    (U := U x₀ ψ) (R := R) (Cw := Cw) (Kq := Kq q) (Cc := Cco qstar) (L := L) (q := q) (qstar := qstar) hγ.2.2 hh0
    hht0 hU0 hR0 hCw hkq w hPsi hwle hwtop htot hKR cont hstep2 hstep3 (fun hct hne => by
      have h0 : qstar < multiIndexAbs k := lt_of_le_of_ne (hjfam hct).2.2.1 (Ne.symm hne)
      exact (hsum3 hct).2 h0) hL1 hRL (by
      have h12 : Cco qstar ≤ Ks := by
        have h13 : Cco qstar ≤ Kq qstar := le_max_left _ _
        exact h13.trans (le_add_of_nonneg_right hKsum)
      have h14 := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 12 * (1 + Cw) by linarith)
      have h15 : 0 ≤ 12 * (1 + Cw) * Ks := mul_nonneg (by linarith) hKs0.le
      linarith only [h14, h15, hKsL])
  -- the linear term
  have hsite : ‖orbDisplaceNorm γ k Df * siteProj M x₀‖ ≤ CqD q * R ^ 200 * υ * fF * h ^ 3 := by
    have hdisp : M3.DisplacedHyp (qc q) R fF υ h γ (multiIndexAbs k) G := by
      refine ⟨⟨hγpos, hγ.2.1⟩, fun hk => hγ.2.2 1 le_rfl, ?_, hfF, hυf, ?_⟩
      · intro k' hk'
        cases hct : cont
        · have h8 := hcoj L hL2 ht hht0 qstar (multiIndexAbs k) (hjump hct).2.2.2.2.1 k' hk'
          rw [← (hjfam hct).1] at h8
          have e : q = qstar := (hjfam hct).2.1
          rw [e]
          exact h8.1.trans (le_max_left _ _)
        · obtain ⟨r, hr, hc1, eγ, -, -, hkq', -⟩ := hfam hct
          have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hh0 (lt_of_lt_of_le one_pos hc1)) hr
          have h8 := (hco3 r hr0 q k' (by omega)).1
          have e : M3.familyDenominators r = γ := eγ.symm
          rw [e] at h8
          exact h8.trans (le_max_left _ _)
      · intro Z hZ k' hk'
        have hZ' : Z = G ∨ Z = Gᴴ := by simpa using hZ
        have h28 : 28 ≤ qc q := le_max_right _ _
        have hk't : multiIndexAbs k' ≤ topq := hk'.trans htop.1
        refine ⟨?_, fun x => ?_⟩
        · have h8 := (horb1 Z hZ' x₀ ψ hψ k' hk't).2.2.1
          refine h8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hfF0.le) (sq_nonneg h))
          exact mul_le_mul h28 (le_self_pow₀ hR1 (by norm_num)) hR0.le (hqc0 q).le
        · have h8 := (horb1 Z hZ' x ψ hψ k' hk't).2.2.2
          refine h8.trans (mul_le_mul_of_nonneg_right ?_ hh0.le)
          exact mul_le_mul (le_trans (by norm_num) h28) (pow_le_pow_right₀ hR1 (by norm_num)) (by positivity)
            (hqc0 q).le
    have hdr := (HD' q ν₀ hν₀ hν₀' L hLD' ε₂ hε₂ (hε₂'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM E η hE hη0 hη1
      s₀ s h1 (h2.trans h6) hs1 hsη H₀ H' g₀ g hH0 hH hbr0 hbr1 υ hυ0 hυ1 hbasic.1 hevo.1 hevo.2.1 hevo.2.2.1
      hevo.2.2.2.1 fF γ (multiIndexAbs k) hdisp hFP G (Set.mem_insert _ _)).2.2 k le_rfl
    have hDf : Df = if adj then (M3.resolventDriftOn S s G Finset.univ)ᴴ
        else M3.resolventDriftOn S s G Finset.univ := by
      change ori (resolventDrift S s G) = _
      rw [resolventDrift_eq]
    rw [hDf]
    exact norm_displace_ori_mul_siteProj_le adj γ k _ x₀ (Or.inr (hdr.2.1 x₀))
  have hlin := inner_colT_le hW0 hR1 hWhi γ k G' Df x₀ ψ hψ (B := CqD q * R ^ 200 * υ * fF * h ^ 3) hh0 hU0 hUlo
    (by have := (hCqD q).le; positivity) hsite htest'
  -- the martingale
  have hmart := sum_inner_colT_sq_le S hSsymm hSnn hSrow hW0 hR0 hWhi G' Wm Nf hNf hγpos hγ.1 hCB hM hbrk x₀ ψ k
    (topq := topq) (q := q) (Kq := Kq q) hh0 hU0 hυ0 hυbb hfF0 htop.1 htot (fun j hj => (hcol x₀ ψ hψ j hj).2)
    (fun j hj y => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (horb1 G' hGH y ψ hψ j hj).2.2.2)
    (fun j hj => (horb1 G' hGH x₀ ψ hψ j hj).2.2.1) htest'
  -- conclusion
  have hV : 0 < h ^ 2 * U x₀ ψ := mul_pos (pow_pos hh0 2) hU0
  have hito := ito_bounds hW0 (γ := γ) k (hγpos _) x₀ ψ G' Df Nf (V := h ^ 2 * U x₀ ψ)
    (E₁ := 2500 * CB * (1 + Cw) ^ 2 * ht ^ 2) (E₂ := CqD q * R ^ 201 * υ * fF * h ^ 2)
    (E₃ := Kq q ^ 2 * (CB * (M : ℝ)⁻¹ * (700 * R ^ 6 * bb * fF * h ^ 2 * (U x₀ ψ)⁻¹)))
    (Ξ := γ (multiIndexAbs k) ^ 2 * h ^ 2 * U x₀ ψ) hV (by ring) hforce (le_of_le_of_eq hlin (by ring)) (by
      refine le_of_le_of_eq hmart ?_
      have := hU0.ne'
      field_simp)
  have hrates := fun t₁ t₂ (ht₁ : sIn ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ sFin) =>
    hrat cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin
      s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump t₁ t₂ ht₁ ht₁₂ ht₂
  have hγt : ∀ t, sIn ≤ t → t ≤ sFin → 0 < γf F t (multiIndexAbs k) := by
    intro t ht1 ht2
    exact ((hrates t t ht1 le_rfl ht2).2.2.2 F hF (multiIndexAbs k)).1 t ht1 ht2
  refine ⟨hito.1, fun t ht1 ht2 => mul_pos (mul_pos (pow_pos (hγt t ht1 ht2) 2) (pow_pos (hfpos t ht1 ht2) 2)) hU0,
    ?_, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hr := hrates t₁ t₂ ht₁ ht₁₂ ht₂
    obtain ⟨hint1, hle1⟩ := (hr.2.2.2 F hF (multiIndexAbs k)).2
    exact rate_integrated (γt := fun t => γf F t (multiIndexAbs k)) (hf := hf) (htf := htf)
      (j := (multiIndexAbs k : ℝ)) (U := U x₀ ψ) (η := η) ht₁₂ hU0
      (fun t ht => hhpos t (ht₁.trans ht.1) (ht.2.trans ht₂)) rfl
      ⟨hγt t₁ ht₁ (ht₁₂.trans ht₂), hγt t₂ (ht₁.trans ht₁₂) ht₂⟩ hint1 hle1 hr.1
  · refine le_trans hito.2.1 ?_
    have h10 : 2 * CqD q ≤ Cq q := le_add_of_nonneg_right (by positivity)
    have h11 : 0 ≤ R ^ 201 * υ * fF * h ^ 2 := by positivity
    have h12 := mul_le_mul_of_nonneg_right h10 h11
    linarith only [h12]
  · refine le_trans hito.2.2 ?_
    have hRU : R⁻¹ ≤ U x₀ ψ := hUlo
    have hUi : (U x₀ ψ)⁻¹ ≤ R := by
      have := inv_anti₀ (inv_pos.2 hR0) hRU
      rwa [inv_inv] at this
    have h10 : 2800 * CB * Kq q ^ 2 ≤ Cq q := le_add_of_nonneg_left (by
      have := (hCqD q).le
      positivity)
    have h11 : R ^ 6 * (U x₀ ψ)⁻¹ ≤ R ^ 10 := by
      refine (mul_le_mul_of_nonneg_left hUi (pow_nonneg hR0.le 6)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hR1 (by norm_num)
    have h14 := mul_le_mul h10 h11 (mul_nonneg (pow_nonneg hR0.le _) (inv_nonneg.2 hU0.le)) (hCq0 q).le
    have h15 : 0 ≤ (M : ℝ)⁻¹ * bb * fF * h ^ 2 := by positivity
    have h16 := mul_le_mul_of_nonneg_right h14 h15
    linarith only [h16]

end QD.Column
