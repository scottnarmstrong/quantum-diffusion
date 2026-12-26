module

public import QD.Statements.M9.M9Locality
public import QD.Proofs.M9Locality.Reduction
public import QD.Proofs.M9Locality.Estimates
public import QD.Lib.CubeBox
public import QD.Lib.SiteFacts

/-!
# Proof of Lemma 14.10 (localization of changes under independent replacement)

 .

## Plan

The paper rotates the Gaussian vector of one group towards an independent copy, controls the bounds on a mesh of angles by a
union bound, continues the real branch between mesh points and localizes the derivatives. Here the same path is used in difference
form, so that no derivative is needed.

* Probability (`Gauss`, `Path`, `Assemble`). Every angle has the original law. The set of coordinates whose input has branches
  with all the bounds is closed (`Closed`). A union bound over the groups (at most `n³`) and the mesh points gives bounds at every
  mesh point. The paper's Gaussian tail bound on the derivative is replaced by the bounds on `‖H‖` at the angles `0, π/4, π/2`,
  which are mesh points and determine the three parts of the input along the rotation.
* Continuation (`Branch`). Between neighbouring mesh points a contraction gives a solution near the branch of the first; the
  uniqueness clauses of Proposition 5.1 identify it with the branch of the second.
* Ranges (`Inverse`). Case (i): conjugation by the exponential of a distance. Case (ii): the assumed tails. The inverses in
  (14.11) are approximated by the polynomials of `PolyinverseClaim`.
* One step (`Step`, `Quant`). The differences of the trace fields, of the resolvents, of `T`, `𝒫`, `𝒞` and `α_τ diag(Tᵗ𝟙)` are
  small away from the group, by the difference form of (14.12).
* One step for all four quantities, and the radius in the two cases (`Reduction`).
* Sum over the steps (`Assemble`) with the numerical estimates (`Estimates`).

Here `B = n^P`, `P = max(C_poly, 4)`, bounds all norms and sizes, `N₀ = 100P + 2N` and `c_N = 50P + N + 4`.
-/

public section

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate

open QD.Lib.CoordLaw

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.Stability.Stmt → QD.M7aExpConjClaim.Stmt → QD.PolyinverseClaim.Stmt → QD.M9Locality.Stmt := by
  intro hSt hConj hPoly a b _ _ _ cstar hc0 hc1
  obtain ⟨cE, hcE, hcombes⟩ := band_combes hConj
  refine ⟨0, 0, fun _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, ?_⟩⟩
  intro p hp _ _ _ _ _ _ _ _ _ _ _ Eb _ hEb2 Cgrid Cpoly Cfac Cside N
  have hγ : 0 < p.γ₄ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hp
    exact h
  set Cf := max Cfac 1 with hCf
  have hCf1 : 1 ≤ Cf := le_max_right _ _
  obtain ⟨β₀, c', C, ε₀, -, hc', hC, hε₀, hP⟩ := hPoly (1 + 3 * Cf) (by linarith)
  set P := max Cpoly 4 with hPd
  set N' := max N 0 with hNd
  have hP4 : 4 ≤ P := le_max_right _ _
  have hN' : 0 ≤ N' := le_max_right _ _
  set N₀ := 100 * P + 2 * N' with hN₀
  have hN₀0 : 0 ≤ N₀ := by linarith
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (eventually_large C Cf ε₀ N₀ c' (max Cgrid 0) (max Cside 0) hcE hγ)
  refine ⟨N₀, 50 * P + N' + 4, J₀, fun D' Jm hJm n M hn hM hlog c hc hdeg Ω mΩ Pr _ ℱ W hW Λ _ hΛ 𝒢 h𝒢 Pgrp _
    case E z₁ z₂ _ hz h1 h2 => ?_⟩
  intro S s τ 𝒬 r mOf Gof Tof Xof Δ vs Single Bnd Quant w
  obtain ⟨hJ, h3C, hJCf, hJε, hlogJ, hA, hrad⟩ := hJ₀ Jm hJm
  have hJ0 : 0 < Jm := by linarith
  have hJ1 : 1 ≤ Jm := by linarith
  -- the sizes
  have hJn : Jm ≤ (n : ℝ) := by
    refine le_trans ?_ hn
    exact Real.self_le_rpow_of_one_le hJ1 (by norm_num)
  have hn100 : (100 : ℝ) ≤ n := hJ.trans hJn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  set B := (n : ℝ) ^ P with hBd
  have hpow : ∀ k : ℕ, (k : ℝ) ≤ P → (n : ℝ) ^ k ≤ B := by
    intro k hk
    rw [hBd, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hk
  have hnB : (n : ℝ) ≤ B := by
    have := hpow 1 (by norm_num; linarith)
    rwa [pow_one] at this
  have hB100 : 100 ≤ B := hn100.trans hnB
  have hB0 : 0 < B := by linarith
  have hNB : (n : ℝ) ^ Cpoly ≤ B := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have hN0 : (0 : ℝ) < (n : ℝ) ^ Cpoly := Real.rpow_pos_of_pos hn0 _
  have hMn : (M : ℝ) ≤ n := hM.trans hJn
  have hsite : Fintype.card Λ = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
  have hsiteB : (Fintype.card Λ : ℝ) ≤ B := by
    rw [hsite, Nat.cast_pow]
    exact hpow 3 (by norm_num; linarith)
  have horb : (Fintype.card (Λ × Fin M) : ℝ) ≤ B := by
    rw [Fintype.card_prod, Fintype.card_fin, hsite, Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left hMn (by positivity)).trans ?_
    rw [← pow_succ]
    exact hpow 4 (by norm_num; linarith)
  have hCfB : Cf ≤ B := hJCf.trans (hJn.trans hnB)
  -- the time
  have hτs : τ = 1 - s := (sub_sub_cancel 1 (Jm ^ (-2 : ℝ))).symm
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs1 : s < 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  -- the parameters
  have hzim : 0 ≤ z₁.im ∧ 0 ≤ z₂.im := by
    rcases hz with ⟨e1, e2⟩ | ⟨h1, h2, -⟩
    · rw [e1, e2]
      simp
    · exact ⟨h1.le, h2 ▸ h1.le⟩
  -- the walk and the cells
  have hS : IsWalk S := isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  set q := max Cgrid 0 * Jm with hq
  have hq0 : 0 ≤ q := mul_nonneg (le_max_right _ _) hJ0.le
  have h𝒬 : Band Subtype.val q 0 𝒬 := cells_band 𝒢 fun Q hQ x hx y hy =>
    ((h𝒢 Q hQ).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0.le)
  -- the accuracy, the degree and the mesh
  set e := (n : ℝ) ^ (-N₀) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hn0.le _
  have heB : e = (B ^ 100 * ((n : ℝ) ^ N') ^ 2)⁻¹ := by
    rw [he, hBd, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_neg hn0.le, hN₀]
    congr 1
    push_cast
    ring
  have ht1 : (1 : ℝ) ≤ (n : ℝ) ^ N' := Real.one_le_rpow hn1 hN'
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hsmall : 2 * B ^ 4 * e ≤ ε₀ := by
    have h96 : B ^ 4 * e ≤ (n : ℝ)⁻¹ := by
      rw [he, hBd, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hN₀]; push_cast; linarith)
    have h2 : 2 * (n : ℝ)⁻¹ ≤ ε₀ := by
      have h3 := hJε.trans hJn
      rw [div_le_iff₀ hε₀] at h3
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]
      linarith
    linarith
  set m := ⌈N₀ * Real.log n / c'⌉₊ + 1 with hmd
  obtain ⟨hexp, hmle⟩ := degree_bounds hN₀0 hc' hn1
  set ν := B ^ 50 * (n : ℝ) ^ N' with hν
  have hν1 : 1 ≤ ν := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) ht1
  set h := ⌈ν⌉₊ with hhd
  have hνh : ν ≤ h := Nat.le_ceil ν
  have hhν : (h : ℝ) ≤ ν + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hh0 : 0 < h := Nat.ceil_pos.2 (by linarith)
  set δ := 14 * B / (h : ℝ) with hδd
  have hδ0 : 0 ≤ δ := by positivity
  obtain ⟨hδB, hsum⟩ := mesh_bounds (B := B) (t := (n : ℝ) ^ N') (δ := δ) (e := e) (h := h) hB100 ht1 hνh
    (by linarith) hδd heB
  -- the range of the resolvents
  set R : ℝ := if case then Jm ^ (5 : ℝ) else Jm ^ (1 + p.γ₄ / 4) with hRd
  have hJR : Jm ≤ R := by
    rw [hRd]
    split_ifs
    · exact Real.self_le_rpow_of_one_le hJ1 (by norm_num)
    · exact Real.self_le_rpow_of_one_le hJ1 (by linarith)
  have hR1 : 1 ≤ R := hJ1.trans hJR
  have hnum : Num Λ M B δ R e Cf β₀ c' C ε₀ m :=
    { sizes := ⟨hB100, horb, hsiteB, hMn.trans hnB, hδ0, hδB⟩
      range := hR1
      err := he0
      err1 := he1
      cf := hCf1
      cfB := hCfB
      cpos := hC.le
      cB := h3C.trans (hJn.trans hnB)
      poly := hP
      deg := Nat.le_add_left 1 _
      exp := hexp
      small := hsmall }
  -- the radius
  have hlogn : Real.log n ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) := by
    refine le_trans (Real.log_le_log hn0 ?_) hlog
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hlogsmall : ∀ y : ℝ, (10 : ℝ) ^ (-16 : ℤ) ≤ y → Real.log n ≤ Jm ^ y := fun y hy =>
    hlogn.trans (Real.rpow_le_rpow_of_exponent_le hJ1 hy)
  have hr : quantRange R q m ≤ r := by
    refine range_le_radius hJ hγ hN₀0 hc' hn1 hmle ?_ (fun hcase => h2 hcase) hA hrad
    have := hlogsmall 1 (by norm_num)
    rwa [Real.rpow_one] at this
  -- the coordinates
  have hw : MeasurePreserving w Pr (coordLaw Λ M s.toNNReal) :=
    ⟨(map_coords (Λ := Λ) hW s.toNNReal).1, (map_coords (Λ := Λ) hW s.toNNReal).2⟩
  -- the bounds, in the form used in the proof
  set Ec : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H G =>
    (case = true → matOpNorm H ≤ Jm ∧ matOpNorm G ≤ Jm ^ (3 : ℝ)) ∧
      (case = false → BlockTailsAtMost (Jm ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N₀)) G) with hEc
  set κ₁ : ℂ → ℂ := fun z => ((1 - s : ℝ) : ℂ) /
    (specGap z (conj z) + ((1 - s : ℝ) : ℂ) * vStarPair (mOf z) (conj (mOf z))) with hκ₁
  set vs₁ : ℂ → ℂ := fun z => vStarPair (mOf z) (conj (mOf z)) with hvs₁
  have hSingle : ∀ H z g, Single H z g ↔
      SingleB S 𝒬 s ((n : ℝ) ^ Cpoly) Cfac Ec z (κ₁ z) (vs₁ z) H g := by
    intro H z g
    change (M4.IsStabilityBranch H S s z g ∧ matOpNorm H ≤ (n : ℝ) ^ Cpoly ∧
      matOpNorm (shiftedResolvent H S s z g) ≤ (n : ℝ) ^ Cpoly ∧
      (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly) ∧
      FactorBounds S τ Cfac (Tof z z g g) (Xof H z z g g)
        (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)) ∧ _ ∧ _) ↔ _
    rw [hτs]
    exact Iff.rfl
  set κ : ℂ := ((1 - s : ℝ) : ℂ) / (Δ + ((1 - s : ℝ) : ℂ) * vs) with hκ
  have hBnd : ∀ H g₁ g₂, Bnd H g₁ g₂ ↔
      (SingleB S 𝒬 s ((n : ℝ) ^ Cpoly) Cfac Ec z₁ (κ₁ z₁) (vs₁ z₁) H g₁ ∧
        SingleB S 𝒬 s ((n : ℝ) ^ Cpoly) Cfac Ec z₂ (κ₁ z₂) (vs₁ z₂) H g₂ ∧
        TransferFactorBounds S (1 - s) Cfac (Tm 𝒬 κ vs g₁ g₂)
          (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ)) ∧
        ‖((1 - s : ℝ) : ℂ) / (Δ + ((1 - s : ℝ) : ℂ) * vs)‖ + ‖alphaTau (1 - s) Δ vs‖ ≤ Cfac := by
    intro H g₁ g₂
    change (Single H z₁ g₁ ∧ Single H z₂ g₂ ∧ TransferFactorBounds S τ Cfac (Tof z₁ z₂ g₁ g₂) (Xof H z₁ z₂ g₁ g₂) ∧
      ‖(τ : ℂ) / (Δ + τ * vs)‖ + ‖alphaTau τ Δ vs‖ ≤ Cfac) ↔ _
    rw [hSingle, hSingle, hτs, and_assoc, and_assoc]
    exact Iff.rfl
  have hclosed : IsClosed {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g₁ g₂, Bnd H g₁ g₂} := by
    have hEcl : IsClosed {p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ | Ec p.1 p.2} :=
      isClosed_case case Jm (Jm ^ (3 : ℝ)) _ _
    have hmain := isClosed_good (S := S) (𝒬 := 𝒬) (s := s) (N := (n : ℝ) ^ Cpoly) (Cf := Cfac) (κ := κ) (vs := vs)
      (z₁ := z₁) (z₂ := z₂) hS hs1 hzim.1 hzim.2 hN0 hEcl (κ₁ z₁) (vs₁ z₁) (κ₁ z₂) (vs₁ z₂)
    by_cases hsc : ‖((1 - s : ℝ) : ℂ) / (Δ + ((1 - s : ℝ) : ℂ) * vs)‖ + ‖alphaTau (1 - s) Δ vs‖ ≤ Cfac
    · convert hmain using 1
      ext H
      exact exists_congr fun g₁ => exists_congr fun g₂ => (hBnd H g₁ g₂).trans (and_iff_left hsc)
    · convert isClosed_empty
      exact Set.eq_empty_of_forall_notMem fun H ⟨g₁, g₂, hb⟩ => hsc ((hBnd H g₁ g₂).1 hb).2
  have hband : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), IsRangeOne H → ∀ (z : ℂ) (g : Λ → ℂ),
      IsUnit (shiftedArg H S s z g) → Ec H (shiftedResolvent H S s z g) →
      Band (fun p : Λ × Fin M => p.1.1) R e (shiftedResolvent H S s z g) := fun H hH z g hu hE =>
    band_of_case hcE hcombes hJ hn1 hN₀0 (hlogsmall (1 / 2) (by norm_num)) hlogJ case S s H hH z g hu hE.1 hE.2
  intro hbad
  refine assemble (B := B) (ρ := quantRange R q m) (ε := B ^ 42 * (e + δ ^ 2)) hw S Pgrp.parts h hh0 Bnd Quant
    hclosed ?_ hr (mul_nonneg (pow_nonneg hB0.le _) (add_nonneg he0 (sq_nonneg _))) hsiteB ?_ hn0 ?_ ?_
  rotate_left
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    refine hsum.trans ?_
    rw [← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left _ _))
  · have hparts : Pgrp.parts.card ≤ n ^ 3 := by
      refine Pgrp.card_parts_le_card.trans_eq ?_
      rw [← hsite, Fintype.card_coe]
    have h5 : ((2 * h + 1 : ℕ) : ℝ) ≤ n * ν := by
      push_cast
      have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ n by linarith) (show 0 ≤ ν by linarith)
      linarith
    have e1 : (n : ℝ) ^ (50 * P + N' + 4) = (n : ℝ) ^ 3 * ((n : ℝ) * ν) := by
      rw [hν, hBd, ← mul_assoc, ← pow_succ, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0,
        ← Real.rpow_natCast, ← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    rw [e1, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hparts) h5 (Nat.cast_nonneg _) (by positivity)
  · exact hbad
  -- one step of the path
  intro Q _ v v' g g' hb k hk j
  have hbk := (hBnd _ _ _).1 (hb k hk.le)
  have hbk' := (hBnd _ _ _).1 (hb (k + 1) hk)
  have hκB : ‖κ‖ ≤ B := by
    have := norm_nonneg (alphaTau (1 - s) Δ vs)
    exact (show ‖κ‖ ≤ Cfac by linarith [hbk.2]).trans ((le_max_left _ _).trans hCfB)
  have hαB : ‖alphaTau (1 - s) Δ vs‖ ≤ B := by
    have := norm_nonneg κ
    exact (show ‖alphaTau (1 - s) Δ vs‖ ≤ Cfac by linarith [hbk.2]).trans ((le_max_left _ _).trans hCfB)
  have hQ : ∀ H₀ f f', Quant H₀ f f' j = quantOf S 𝒬 s κ (alphaTau (1 - s) Δ vs) vs z₁ z₂ H₀ f f' j := by
    intro H₀ f f'
    change (match j with
      | 0 => Tof z₁ z₂ f f'
      | 1 => formP (Tof z₁ z₂ f f')
      | 2 => comparisonC (Tof z₁ z₂ f f') (transfer S τ (Xof H₀ z₁ z₂ f f'))
      | 3 => alphaTau τ Δ vs • Matrix.diagonal ((Tof z₁ z₂ f f')ᵀ *ᵥ fun _ => 1)) = _
    rw [hτs]
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  rw [hQ, hQ]
  exact one_step hSt hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1') hc hdeg hnum hs0 hs1 hq0 h𝒬 (cells_bd 𝒢)
    hzim.1 hzim.2 hN0 hNB
    (le_max_left _ _) hband hκB hαB Q v v' hh0 hδd (fun i hi => ((hBnd _ _ _).1 (hb i hi)).1.1.2.1.trans hNB)
    hbk.1 hbk'.1 j

end QD.M9Locality
