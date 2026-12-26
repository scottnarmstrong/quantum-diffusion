module

public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Operator
public import QD.Statements.M4.Ward
public import QD.Statements.M4.Weighted
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Statements.M4.M4FourthparamClaim
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proof of proposition 8.8 (Proposition 8.8)

The bounds (8.7) and (8.8) from the orbital tests (proof of Proposition 8.8).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder NNReal

namespace QD.Orbitalbounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Removing the two weights: if `W ≥ R⁻¹` then `‖G^{(k)}‖ ≤ R ‖Φ_k‖`. -/
private lemma norm_displaced_le (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (R : ℝ) (hR : 0 < R) (hW : ∀ x, R⁻¹ ≤ M4.weightField S g₀ x) :
    matOpNorm (orbDisplaceNorm γ k G) ≤ R * matOpNorm (M4.weightedDisplaced S g₀ γ k G) := by
  set A := orbDisplaceNorm γ k G with hA
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    orbDiag (fun x => ((√(M4.weightField S g₀ x) : ℝ) : ℂ)) with hD
  set E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    orbDiag (fun x => (((√(M4.weightField S g₀ x))⁻¹ : ℝ) : ℂ)) with hE
  have hpos : ∀ x, 0 < √(M4.weightField S g₀ x) := fun x =>
    Real.sqrt_pos.2 (lt_of_lt_of_le (inv_pos.2 hR) (hW x))
  have hED : E * D = 1 := by
    rw [hE, hD, orbDiag, orbDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hpos p.1).ne', Complex.ofReal_one]
  have hDE : D * E = 1 := by
    rw [hE, hD, orbDiag, orbDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos p.1).ne', Complex.ofReal_one]
  have hEn : ‖E‖ ≤ √R := by
    rw [hE, orbDiag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.2 hR) (hW p.1)) hR).2 (hW p.1)
  have hkey : A = E * (D * A * D) * E := by
    calc A = (E * D) * A * (D * E) := by rw [hED, hDE, Matrix.one_mul, Matrix.mul_one]
      _ = E * (D * A * D) * E := by simp only [Matrix.mul_assoc]
  have hn : ∀ B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, matOpNorm B = ‖B‖ := fun B => rfl
  have hΦ : M4.weightedDisplaced S g₀ γ k G = D * A * D := rfl
  rw [hn, hn, hΦ]
  calc ‖A‖ = ‖E * (D * A * D) * E‖ := congrArg norm hkey
    _ ≤ ‖E‖ * ‖D * A * D‖ * ‖E‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ √R * ‖D * A * D‖ * √R := by gcongr
    _ = (√R * √R) * ‖D * A * D‖ := by ring
    _ = R * ‖D * A * D‖ := by rw [Real.mul_self_sqrt hR.le]

/-- A constant is absorbed by the gap `𝖿^{0.9/q}` once `L` is large. -/
private lemma absorb_const (C L f k : ℝ) (q : ℕ) (hq : 0 < q) (hk : k + 1 ≤ q)
    (hL : 2 * (max 1 C) ^ ((q : ℝ) / (9 / 10 * (1 / 10 ^ 4))) ≤ L) (hL2 : 2 ≤ L)
    (hf : (L / 2) ^ (1 / 10 ^ 4 : ℝ) ≤ f) : C * f ^ (1 / 10 + 9 / 10 * k / q) ≤ f := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hm : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hm0 : (0 : ℝ) ≤ max 1 C := by linarith
  have hf1 : 1 ≤ f := le_trans (Real.one_le_rpow (by linarith) (by positivity)) hf
  have hf0 : 0 < f := by linarith
  have h1 : (max 1 C) ^ ((q : ℝ) / (9 / 10 * (1 / 10 ^ 4))) ≤ L / 2 := by linarith
  have h2 : max 1 C ≤ f ^ (9 / 10 / (q : ℝ)) := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) h1
      (show (0 : ℝ) ≤ 9 / 10 * (1 / 10 ^ 4) / q by positivity)
    rw [← Real.rpow_mul hm0] at h3
    have he : (q : ℝ) / (9 / 10 * (1 / 10 ^ 4)) * (9 / 10 * (1 / 10 ^ 4) / q) = 1 := by
      field_simp
    rw [he, Real.rpow_one] at h3
    refine h3.trans ?_
    have h4 : (L / 2) ^ (9 / 10 * (1 / 10 ^ 4) / (q : ℝ))
        = ((L / 2) ^ (1 / 10 ^ 4 : ℝ)) ^ (9 / 10 / (q : ℝ)) := by
      rw [← Real.rpow_mul (by linarith)]
      congr 1
      ring
    rw [h4]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hf (by positivity)
  have h5 : 1 / 10 + 9 / 10 * k / q ≤ 1 - 9 / 10 / (q : ℝ) := by
    have h6 : 9 / 10 * k / q + 9 / 10 / (q : ℝ) = 9 / 10 * ((k + 1) / q) := by ring
    have h7 : (k + 1) / (q : ℝ) ≤ 1 := (div_le_one hq').2 hk
    linarith
  calc C * f ^ (1 / 10 + 9 / 10 * k / q) ≤ f ^ (9 / 10 / (q : ℝ)) * f ^ (1 - 9 / 10 / (q : ℝ)) :=
        mul_le_mul ((le_max_right _ _).trans h2) (Real.rpow_le_rpow_of_exponent_le hf1 h5)
          (Real.rpow_nonneg hf0.le _) (Real.rpow_nonneg hf0.le _)
    _ = f := by
        rw [← Real.rpow_add hf0]
        rw [add_sub_cancel, Real.rpow_one]

/-- `υ 𝖿 ≤ 1` for the continuation. -/
private lemma upsilonCont_mul_fCont_le (J ν₀ Cd h hJ : ℝ) (hν : ν₀ ≤ 1 / 10 ^ 16) (hJ2 : 2 ≤ J)
    (hCd : 1 ≤ Cd) (hL : 16 * Cd ^ 2 ≤ J) (hh : J / 2 ≤ h) (hhJ : 0 ≤ hJ) (hle : hJ ≤ h) :
    M4.upsilonCont (M3.lengthR J ν₀) (M3.familyLength Cd M3.baseLengthExp J h hJ) h * M4.fCont h ≤ 1 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hCd0 : 0 ≤ Cd := by linarith
  set e : ℝ := 1 / 10 ^ 8 with he
  have hJe : 1 ≤ J ^ e := Real.one_le_rpow hJ1 (by positivity)
  set hd := M3.familyLength Cd M3.baseLengthExp J h hJ with hhd
  have hd0 : 0 ≤ hd := by
    rw [hhd, M3.familyLength]
    exact mul_nonneg hh0.le (hCd0.trans (le_max_left _ _))
  have hdle : hd ≤ Cd * J ^ e * h := by
    rw [hhd, M3.familyLength, M3.baseLengthExp, ← he, mul_comm _ h]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hh0.le
    · exact le_mul_of_one_le_right hCd0 hJe
    · have h1 : (hJ / h) ^ (1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hhJ hh0.le) ((div_le_one hh0).2 hle) (by positivity)
      calc J ^ e * (hJ / h) ^ (1 / 4 : ℝ) ≤ J ^ e * 1 :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ Cd * J ^ e := by
            rw [mul_one]
            exact le_mul_of_one_le_left (by linarith) hCd
  have hR : M3.lengthR J ν₀ ^ 2 ≤ J ^ (2 / 10 ^ 16 : ℝ) := by
    rw [M3.lengthR, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    push_cast
    linarith
  have hsq : hd ^ (1 / 2 : ℝ) ≤ Cd ^ (1 / 2 : ℝ) * J ^ (e / 2) * h ^ (1 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow hd0 hdle (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hCd0 (by linarith)) hh0.le, Real.mul_rpow hCd0 (by linarith),
      ← Real.rpow_mul hJ0.le]
    ring_nf
  have hhpow : h ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ) ≤ 2 * J ^ (-(4999 / 10000) : ℝ) := by
    have h1 : h ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ) = h ^ (-(4999 / 10000) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hh0, ← Real.rpow_add hh0]
      congr 1
      norm_num
    rw [h1]
    refine (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < J / 2) hh (by norm_num)).trans ?_
    rw [Real.div_rpow hJ0.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ0.le _)
    calc (2 : ℝ) ^ (4999 / 10000 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hCdsq : Cd ^ (1 / 2 : ℝ) = √Cd := (Real.sqrt_eq_rpow _).symm
  have hfinal : 2 * √Cd * J ^ (-(1 / 4) : ℝ) ≤ 1 := by
    have h1 : (16 * Cd ^ 2) ^ (1 / 4 : ℝ) ≤ J ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL (by positivity)
    have h2 : (16 * Cd ^ 2) ^ (1 / 4 : ℝ) = 2 * √Cd := by
      have h3 : (16 : ℝ) * Cd ^ 2 = (2 * √Cd) ^ 4 := by
        rw [mul_pow, show (√Cd) ^ 4 = ((√Cd) ^ 2) ^ 2 by ring, Real.sq_sqrt hCd0]
        norm_num
      rw [h3, one_div]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [h2] at h1
    rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hJ0 _)).2 h1
  have hJpow : J ^ (2 / 10 ^ 16 : ℝ) * J ^ (e / 2) * J ^ (-(4999 / 10000) : ℝ) ≤ J ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    rw [he]
    norm_num
  have hfC : M4.fCont h = h ^ (1 / 10 ^ 4 : ℝ) := rfl
  rw [M4.upsilonCont, hfC]
  calc M3.lengthR J ν₀ ^ 2 * hd ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ)
      ≤ J ^ (2 / 10 ^ 16 : ℝ) * (Cd ^ (1 / 2 : ℝ) * J ^ (e / 2) * h ^ (1 / 2 : ℝ)) * h⁻¹ *
          h ^ (1 / 10 ^ 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hh0.le))
          (Real.rpow_nonneg hh0.le _)
        exact mul_le_mul hR hsq (Real.rpow_nonneg hd0 _) (Real.rpow_nonneg hJ0.le _)
    _ = J ^ (2 / 10 ^ 16 : ℝ) * J ^ (e / 2) * √Cd * (h ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ)) := by
        rw [hCdsq]
        ring
    _ ≤ J ^ (2 / 10 ^ 16 : ℝ) * J ^ (e / 2) * √Cd * (2 * J ^ (-(4999 / 10000) : ℝ)) :=
        mul_le_mul_of_nonneg_left hhpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hJ0.le _)
          (Real.rpow_nonneg hJ0.le _)) (Real.sqrt_nonneg _))
    _ = 2 * √Cd * (J ^ (2 / 10 ^ 16 : ℝ) * J ^ (e / 2) * J ^ (-(4999 / 10000) : ℝ)) := by ring
    _ ≤ 2 * √Cd * J ^ (-(1 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_left hJpow (by positivity)
    _ ≤ 1 := hfinal

/-- Proposition 8.8 from its inputs. -/
theorem proof : QD.M4Columns.Stmt → QD.Operator.Stmt → QD.Ward.Stmt → QD.Weighted.Stmt → QD.M4BasicconsClaim.Stmt →
    QD.M4FourthparamClaim.Stmt → QD.Orbitalbounds.Stmt := by
  intro hCol hOp hWard hWt hBas hFour cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo
  obtain ⟨cC, _, hOp1⟩ := hOp
  obtain ⟨Cq, _, hOp2⟩ := hOp1 cstar hc0 hc1 a b ha hab hb
  obtain ⟨L₁, hL₁, hOp3⟩ := hOp2 qpol qstar fo
  obtain ⟨L₂, _, hFour1⟩ := hFour cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo
  obtain ⟨CW, _, hWard1⟩ := hWard cstar hc0 hc1 a b ha hab hb
  set T : ℕ → ℝ := fun q => 2 * (max 1 (Cq q)) ^ ((q : ℝ) / (9 / 10 * (1 / 10 ^ 4))) with hT
  have hT0 : ∀ q, 0 ≤ T q := fun q => by
    have : (0 : ℝ) ≤ max 1 (Cq q) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg zero_le_two (Real.rpow_nonneg this _)
  set Tsum : ℝ := ((qstar :: fo).map T).sum with hTsum
  have hlist : ∀ x ∈ (qstar :: fo).map T, (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
    exact hT0 q
  have hTs0 : 0 ≤ Tsum := List.sum_nonneg hlist
  have hTle : ∀ q ∈ qstar :: fo, T q ≤ Tsum := fun q hq =>
    List.single_le_sum hlist _ (List.mem_map_of_mem hq)
  have hCd2 : (0 : ℝ) ≤ 16 * Cd ^ 2 := by positivity
  refine ⟨L₁ + L₂ + Tsum + 16 * Cd ^ 2, by linarith, ?_⟩
  intro ν₀ hν0 hν1 L hL n Λ hcube c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hηz hs1 hs2
    H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax further hfc hcont hjump S z R G₀ G hf htf h ht hJ hdf hd ff fF υ
    Fams γf ordOf topOf W U p tests basic hbasic htests
  have hL2' : 0 ≤ L₂ := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hR : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hcol := hCol.2 cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν1 L hL2 n Λ hcube c hc hdeg M hM E η
    hE hη0 hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont
    hjump hbasic htests
  have hop := (hOp3 ν₀ hν0 hν1 L (by linarith) n Λ hcube c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s hs₀ hsIn
    hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax Cd hfc hcont hjump).2 hbasic htests
  have hward := (hWard1 qpol qstar Cd fo ν₀ hν0 hν1 L hL2 n Λ hcube c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s
    hs₀ hsIn hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic).2
  have hwt := hWt cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν1 L hL2 n Λ hcube c hc hdeg M hM E η
    hE hη0 hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont
    hjump
  have hbas := hBas cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν1 L hL2 n Λ hcube c hc hdeg M hM E η
    hE hη0 hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont
    hjump hbasic.1
  have hfour := (hFour1 ν₀ hν0 hν1 L (by linarith) n Λ hcube c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s
    hs₀ hsIn hlt hsFin hηz hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic.1).1
  have hW : ∀ x, R⁻¹ ≤ M4.weightField S g₀ x := fun x => (hbas x).2.2.1
  have hh : L / 2 ≤ h := hbasic.1.2.1
  -- `𝖿 ≥ (L/2)^{10⁻⁴}`
  have hfF : (L / 2) ^ (1 / 10 ^ 4 : ℝ) ≤ fF := by
    have hfF' : fF = if cont then M4.fCont h else M4.fJump L := rfl
    rw [hfF']
    split
    · exact Real.rpow_le_rpow (by linarith) hh (by positivity)
    · exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hfF0 : 0 ≤ fF := le_trans (Real.rpow_nonneg (by linarith) _) hfF
  -- `υ 𝖿 ≤ 1`
  have hυf : υ * fF ≤ 1 := by
    have hfF' : fF = if cont then M4.fCont h else M4.fJump L := rfl
    have hυ' : υ = if cont then M4.upsilonCont R hd h else M4.upsilonJump L := rfl
    rw [hfF', hυ']
    cases hct : cont with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [M4.upsilonJump, M4.fJump, ← Real.rpow_add hL0]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    | true =>
      simp only [ite_true]
      obtain ⟨hLJ, htJ, _, _, _, _, hCd, _⟩ := hcont hct
      have hτ : 0 < 1 - s + η := by
        rcases eq_or_lt_of_le hη0 with h0 | h0
        · have := hηz h0.symm
          linarith
        · linarith
      have hτJ : 1 - s + η ≤ 1 - timeOf J + η := by linarith
      have hle : hf (timeOf J) ≤ h :=
        Real.rpow_le_rpow_of_nonpos hτ hτJ (by norm_num)
      have hhJ0 : 0 ≤ hf (timeOf J) := Real.rpow_nonneg (by linarith) _
      have key := upsilonCont_mul_fCont_le J ν₀ Cd h (hf (timeOf J)) hν1 (by linarith) hCd (by linarith)
        (by linarith) hhJ0 hle
      have hRJ : R = M3.lengthR J ν₀ := by
        change M3.lengthR L ν₀ = M3.lengthR J ν₀
        rw [hLJ]
      rw [hRJ]
      exact key
  have hq : ∀ F ∈ Fams, 0 < ordOf F ∧ ordOf F ∈ qstar :: fo := by
    intro F hF
    rcases hF with rfl | ⟨hct, F', hF', rfl⟩
    · refine ⟨?_, List.mem_cons_self⟩
      cases hct : cont with
      | false => exact (hjump hct).2.2.2.2.1
      | true => exact (hcont hct).2.2.2.2.2.1
    · obtain ⟨_, _, _, _, _, h1, _, h2⟩ := hcont hct
      refine ⟨lt_of_lt_of_le h1 (h2 F' hF').1, List.mem_cons_of_mem _ ?_⟩
      exact (List.of_mem_zip hF').1
  refine ⟨?_, ?_⟩
  · intro F hF G' hG' x₀ ψ hψ k hk
    have hc3 := (hcol F hF G' hG' x₀ ψ hψ k hk).2.1
    have hfourp : √(∑ x, p G' x₀ ψ x ^ 2) ≤ υ * h := by
      refine le_trans (Real.sqrt_le_sqrt ?_) (hfour x₀ ψ hψ).1
      have htests' := htests
      cases hct : cont with
      | false =>
        simp only [tests, hct, Bool.false_eq_true, ite_false] at htests'
        have := ((htests' G' hG').1 x₀ ψ hψ).1
        rw [M4.FourthPowerTest, one_mul] at this
        simpa only [Bool.false_eq_true, ite_false] using this
      | true =>
        simp only [tests, hct, ite_true] at htests'
        have := ((htests' G' hG').1 x₀ ψ hψ).1
        rw [M4.FourthPowerTest, one_mul] at this
        simpa only [ite_true] using this
    refine ⟨(hward G' hG' x₀ ψ hψ).1.2.2, hfourp, hυf, ?_, hc3⟩
    have hΦ : matOpNorm (M4.weightedDisplaced S g₀ (γf F s) k G') ≤ 28 * fF * h ^ 2 := by
      by_cases hko : multiIndexAbs k ≤ ordOf F
      · have h1 := hop.1 F hF G' hG' k hko
        rcases lt_or_eq_of_le hko with hlt' | heq
        · refine h1.2.1.trans ?_
          have hTq := hTle (ordOf F) (hq F hF).2
          have habs := absorb_const (Cq (ordOf F)) L fF (multiIndexAbs k : ℝ) (ordOf F) (hq F hF).1
            (by exact_mod_cast hlt') (by
              change T (ordOf F) ≤ L
              linarith) hL2 hfF
          refine (mul_le_mul_of_nonneg_right habs (sq_nonneg h)).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
        · exact h1.2.2 heq
      · rcases hF with rfl | ⟨hct, F', hF', rfl⟩
        · cases hct : cont with
          | false =>
            have htop : topOf none = qmax := by simp only [topOf, hct, Bool.false_eq_true, ite_false]
            have hord : ordOf none = qstar := rfl
            exact hop.2.1 hct G' hG' k (by omega) (by omega)
          | true =>
            have htop : topOf none = qstar := by simp only [topOf, hct, ite_true]
            have hord : ordOf none = qstar := rfl
            omega
        · have htop : topOf (some F') = F'.1 := rfl
          have hord : ordOf (some F') = F'.1 := rfl
          omega
    refine (norm_displaced_le S g₀ (γf F s) k G' R hR hW).trans ?_
    calc R * matOpNorm (M4.weightedDisplaced S g₀ (γf F s) k G') ≤ R * (28 * fF * h ^ 2) :=
          mul_le_mul_of_nonneg_left hΦ hR.le
      _ = 28 * R * fF * h ^ 2 := by ring
  · intro Cw hCw F hF G' hG' x₀ ψ hψ k hk
    exact (hwt Cw hbasic htests hCw F hF k hk).1 G' hG' x₀ ψ hψ

end QD.Orbitalbounds
