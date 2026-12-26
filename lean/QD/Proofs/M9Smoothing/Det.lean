module

public import QD.Statements.M1.M1Majorization
public import QD.Proofs.M9Smoothing.Core

/-!
# The sizes, and the deterministic end of the proof

On the event where `‖Y‖ ≤ J₊^{-5γ₂/4}`: "Lemma 5.7 gives the continuation" and
"`ℱ - ℱᵗ = (1-b₊)⁻¹ T (Ψᵗ - Ψ) Tᵗ`" (proof of Lemma 14.12 ).
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.Smooth QD.Lib.CoordLaw
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

/-- The elementary consequences of `J₋` large, `J₊ ≥ J₋^{40}` and `n ≥ J₊^{80}`. -/
structure Sizes (Jm Jp : ℝ) (n : ℕ) : Prop where
  J1 : 1 ≤ Jm
  Jp1 : 1 ≤ Jp
  hJpJ : Jm ≤ Jp
  h80 : Jp ^ 80 ≤ n
  n1 : (1 : ℝ) ≤ n
  hJmn : Jm ≤ n
  hJm80 : Jm ^ 80 ≤ n
  hJ3 : Jm ^ (3 : ℝ) ≤ n
  bp0 : 0 < smoothingRatio Jm Jp
  bph : smoothingRatio Jm Jp ≤ 1 / 2
  bpn : 1 / smoothingRatio Jm Jp ≤ n
  L0 : 0 < ⌈Jm ^ 10⌉₊
  Ln : ⌈Jm ^ 10⌉₊ ≤ n
  J8 : Jm ^ (8 : ℝ) ≤ (⌈Jm ^ 10⌉₊ : ℕ)
  L6 : 6 * ((⌈Jm ^ 10⌉₊ : ℕ) : ℝ) ≤ 12 * Jm ^ (10 : ℝ)

lemma sizes {Jm Jp : ℝ} {n : ℕ} (hJ2 : 2 ≤ Jm) (hJp : Jm ^ (40 : ℝ) ≤ Jp) (hn : Jp ^ (80 : ℝ) ≤ n) :
    Sizes Jm Jp n := by
  have J1 : 1 ≤ Jm := by linarith only [hJ2]
  have J0 : 0 < Jm := by linarith only [hJ2]
  have hJp40 : Jm ^ 40 ≤ Jp := by
    have e : Jm ^ (40 : ℝ) = Jm ^ 40 := by rw [← Real.rpow_natCast Jm 40, Nat.cast_ofNat]
    rwa [e] at hJp
  have hJpJ : Jm ≤ Jp := le_trans (le_self_pow₀ J1 (by norm_num)) hJp40
  have Jp1 : 1 ≤ Jp := J1.trans hJpJ
  have h80 : Jp ^ 80 ≤ n := by
    have e : Jp ^ (80 : ℝ) = Jp ^ 80 := by rw [← Real.rpow_natCast Jp 80, Nat.cast_ofNat]
    rwa [e] at hn
  have hJpn : Jp ≤ n := le_trans (le_self_pow₀ Jp1 (by norm_num)) h80
  have hJmn : Jm ≤ n := hJpJ.trans hJpn
  have n1 : (1 : ℝ) ≤ n := J1.trans hJmn
  have hJm80 : Jm ^ 80 ≤ n := le_trans (pow_le_pow_left₀ J0.le hJpJ 80) h80
  have hJ10 : 1 ≤ Jm ^ 10 := one_le_pow₀ J1
  have hLge : Jm ^ 10 ≤ (⌈Jm ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have hLle : ((⌈Jm ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * Jm ^ 10 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Jm ^ 10 by positivity)
    linarith only [h, hJ10]
  have bp0 : 0 < smoothingRatio Jm Jp := by
    rw [smoothingRatio]
    exact div_pos (pow_pos J0 _) (pow_pos (by linarith only [Jp1]) _)
  have bph : smoothingRatio Jm Jp ≤ 1 / 2 := by
    rw [smoothingRatio, div_le_iff₀ (pow_pos (by linarith only [Jp1] : 0 < Jp) _)]
    have h3 : 2 * Jm ≤ Jp := by
      have h4 : Jm ^ 2 ≤ Jm ^ 40 := pow_le_pow_right₀ J1 (by norm_num)
      have h6 : 2 * Jm ≤ Jm ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hJ2 J0.le
      exact h6.trans (h4.trans hJp40)
    have h5 := pow_le_pow_left₀ (by linarith only [J0]) h3 2
    rw [mul_pow] at h5
    have h7 := sq_nonneg Jm
    linarith only [h5, h7]
  refine
    { J1 := J1, Jp1 := Jp1, hJpJ := hJpJ, h80 := h80, n1 := n1, hJmn := hJmn, hJm80 := hJm80
      hJ3 := ?_, bp0 := bp0, bph := bph, bpn := ?_, L0 := ?_, Ln := ?_, J8 := ?_, L6 := ?_ }
  · have e : Jm ^ (3 : ℝ) = Jm ^ 3 := by rw [← Real.rpow_natCast Jm 3, Nat.cast_ofNat]
    rw [e]
    exact (pow_le_pow_right₀ J1 (by norm_num)).trans hJm80
  · have h3 : Jp ^ 2 ≤ n := le_trans (pow_le_pow_right₀ Jp1 (by norm_num)) h80
    rw [smoothingRatio, one_div_div]
    exact (div_le_self (sq_nonneg _) (one_le_pow₀ J1)).trans h3
  · exact_mod_cast lt_of_lt_of_le one_pos (hJ10.trans hLge)
  · have h3 : 2 * Jm ^ 10 ≤ Jm ^ 11 := by
      rw [pow_succ' Jm 10]
      exact mul_le_mul_of_nonneg_right hJ2 (by positivity)
    exact_mod_cast hLle.trans (h3.trans ((pow_le_pow_right₀ J1 (by norm_num)).trans hJm80))
  · have e : Jm ^ (8 : ℝ) = Jm ^ 8 := by rw [← Real.rpow_natCast Jm 8, Nat.cast_ofNat]
    rw [e]
    exact (pow_le_pow_right₀ J1 (by norm_num)).trans hLge
  · have e : Jm ^ (10 : ℝ) = Jm ^ 10 := by rw [← Real.rpow_natCast Jm 10, Nat.cast_ofNat]
    rw [e]
    linarith only [hLle]

/-- `𝒞` of the input through the transfer at `τ = 1 - s`. -/
lemma CofH_eq {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    CofH S J E 𝒢 H = comparisonC (TofH S J E 𝒢 H) (transfer S (tauOf J)
      (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H))
        (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H))ᴴ)) := by
  have e : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  unfold CofH realC TofH
  rw [e]

/-- The continuation exists and its antisymmetric part is small when `‖Y‖` is. -/
lemma antisymm_of_small (hmaj : QD.M1Majorization.Stmt) {a0 : Fin 3 → ℤ} {n M L : ℕ} [Nonempty (cube a0 n)]
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hbox : IsBox (cube a0 n)) (c : Cond)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {Jm Jp E ε : ℝ}
    {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ} (hz : Sizes Jm Jp n)
    (hrun : Run (walkMatrix c (cube a0 n)) M L Jm E (smoothingRatio Jm Jp) ε cstar)
    {v : CubeDirection (cube a0 n) M → ℝ} (hv : v ∈ B2 (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε)
    {γ γ₂ : ℝ} (hγ0 : 0 < γ) (h2 : γ₂ ≤ γ) (hJ5 : (5 : ℝ) ^ (4 / γ) ≤ Jm)
    (hsmall : ‖Yv (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp) v‖ ≤
      Jp ^ (-(5 * γ / 4)))
    {g : cube a0 n → ℂ}
    (hg : IsPositiveBranch (coordMatrix (walkMatrix c (cube a0 n)) v) (walkMatrix c (cube a0 n)) (timeOf Jm) E g) :
    let S := walkMatrix c (cube a0 n)
    let G := shiftedResolvent (coordMatrix S v) S (timeOf Jm) (E : ℂ) g
    let F := continuedTransfer S Jm Jp (twoRes G Gᴴ)
    IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
      matOpNorm (F - Fᵀ) ≤ Jp ^ (-γ₂) := by
  intro S G F
  have J1 := hz.J1
  have Jp1 := hz.Jp1
  have J0 : 0 < Jm := by linarith only [J1]
  have Jp0 : 0 < Jp := by linarith only [Jp1]
  have hbp0 := hz.bp0
  have hbph := hz.bph
  set bp := smoothingRatio Jm Jp with hbp
  set H := coordMatrix S v with hH
  have hHh : H.IsHermitian := QD.Lib.CoordHerm.coordMatrix_herm S v
  have hgood : Good S Jm E 𝒢 n Cpoly Cfac ε H := hv.1
  have hgs : gsel S Jm E H = g := gsel_eq hrun.ctx hHh hg
  have hs01 := timeOf_mem J1
  have hs'01 := timeOf_mem Jp1
  have hτ' : tauOf Jp = bp * tauOf Jm := by
    have e2 : ∀ x : ℝ, 0 ≤ x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
      rw [Real.rpow_neg hx, Real.rpow_two]
    rw [tauOf, tauOf, e2 Jm J0.le, e2 Jp Jp0.le, hbp, smoothingRatio]
    have : Jm ^ 2 ≠ 0 := pow_ne_zero _ J0.ne'
    field_simp
  have hδ' : timeOf Jp - timeOf Jm = tauOf Jm - bp * tauOf Jm := by
    rw [← hτ']
    simp only [timeOf, tauOf]
    ring
  have hss : timeOf Jm ≤ timeOf Jp := by
    have h3 : bp * tauOf Jm ≤ tauOf Jm :=
      mul_le_of_le_one_left (Real.rpow_nonneg J0.le _) (by linarith only [hbph])
    linarith only [h3, hδ']
  have hs'1 : timeOf Jp < 1 := by
    have : 0 < Jp ^ (-2 : ℝ) := Real.rpow_pos_of_pos Jp0 _
    rw [timeOf]
    linarith only [this]
  have hM1 := (hmaj cstar hc0 hc12 (cube a0 n) hbox c hc hdeg M hM H hHh 0 le_rfl (timeOf Jm) (timeOf Jp) hs01.1
    hss hs'01.2 (by linarith only [hs'1]) E E true false g g (Or.inr ⟨rfl, hg⟩) (Or.inr ⟨rfl, hg⟩)).1
  have hMU : IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) := hM1
  refine ⟨hMU, ?_⟩
  have gd := good_data hrun.ctx hrun.var hrun.energy hrun.eps0 hrun.eps14 hgood
  have hfac := hgood.2.2.2.2.2.2.1.1.2.2.1
  rw [hgs] at hfac
  have hT : ‖TofH S Jm E 𝒢 H - 1‖ ≤ 1 / 2 := gd.1.2.1
  have hTu : IsUnit (TofH S Jm E 𝒢 H) := by
    have h3 := isUnit_one_sub_of_norm_lt_one (x := 1 - TofH S Jm E 𝒢 H)
      (by rw [norm_sub_rev]; linarith only [hT])
    rwa [sub_sub_cancel] at h3
  have hWu := (isUnit_W_and_norm_psi hrun.frame.walk Jm hbp0 hbph hrun.frame.eta gd.1).1
  have hC : CofH S Jm E 𝒢 H = comparisonC (TofH S Jm E 𝒢 H) (transfer S (tauOf Jm) (twoRes G Gᴴ)) := by
    rw [CofH_eq, hgs]
  rw [hC] at hWu
  have hF : F = ((1 - bp : ℝ) : ℂ)⁻¹ • (1 - TofH S Jm E 𝒢 H * PsiofH S Jm E 𝒢 bp H * (TofH S Jm E 𝒢 H)ᵀ) := by
    have h3 := transfer_continuation_eq S (twoRes G Gᴴ) (TofH S Jm E 𝒢 H) (τ := tauOf Jm) (b := bp)
      (by linarith only [hbph]) hfac (hδ' ▸ hMU) hTu hWu
    rw [← hC, ← hδ', ← hτ'] at h3
    exact h3
  have hnorm := norm_antisymm_le (Ψ := PsiofH S Jm E 𝒢 bp H) (F := F) hbph hT hF
  have hYv : Yv S Jm E 𝒢 Cpoly Cfac ε bp v =
      Complex.I • (PsiofH S Jm E 𝒢 bp H - (PsiofH S Jm E 𝒢 bp H)ᵀ) := by
    rw [Yv, ite_eq_left hv, ← hH]
  rw [← hYv] at hnorm
  change ‖F - Fᵀ‖ ≤ Jp ^ (-γ₂)
  refine hnorm.trans ((mul_le_mul_of_nonneg_left hsmall (by norm_num)).trans ?_)
  have h5 : 5 ≤ Jp ^ (γ / 4) := by
    have h3 : (5 : ℝ) ^ (4 / γ) ≤ Jp := hJ5.trans hz.hJpJ
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3
      (show 0 ≤ γ / 4 from div_nonneg hγ0.le (by norm_num))
    rw [← Real.rpow_mul (by norm_num)] at h4
    have e3 : 4 / γ * (γ / 4) = 1 := by
      have := hγ0.ne'
      field_simp
    rwa [e3, Real.rpow_one] at h4
  refine le_trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg Jp0.le _)) ?_
  rw [← Real.rpow_add Jp0]
  refine Real.rpow_le_rpow_of_exponent_le Jp1 ?_
  linarith only [h2]

end QD.M9Smoothing
