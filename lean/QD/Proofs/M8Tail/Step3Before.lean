module

public import QD.Proofs.M8Tail.Step3FarSet
public import QD.Proofs.M8Tail.Step3Num
public import QD.Proofs.M8Tail.Step4Bad

/-!
# Step 3 of Lemma 13.9 along one path: the data before the first correction

"Apply (13.25) with `m = 1` to the data before the correction. [...] The same shell sum as in Step 2 bounds the remaining
part, since `h(s')/h(s₀) ≤ ℓ_in^{4·10^{-8}}`."

`step3_before`: in the case `s₁ = s₀` (`1 + η - (1 - s' + η)ℓ_in^{8·10^{-8}} ≤ s₀`), in the range `h̃(s') ≤ h(s')L`, the far
row mass of `op 𝒴_{s'-s₀}(X₀)` at radius `rad ℓ_in s'` is at most `h(s')²ℓ_in^{-3·10^{-8}}/2`, for `X₀ = 𝒳(G, G^*)` of the
initial data `H₀` (`InitialClauses` at `s₀`). It applies `step3_far_set` (crude bounds and profile of `H₀`, order `q_in`, length
`ℓ_in`) with `r = ⌊ρ/2⌋ - 1`, and `hsep` from `SepAt` at `s'` for `𝒴_{s'-s₀}(X₀)`, whose `‖·‖ ≤ 4h(s')²` and errors come from
`DetDampingAt` at `s₀` (distance `≤ μ₀ < μ`, errors `≤ 1/4`, `hd ≤ ℓ_in/2 ≤ h(s₀)`); then `step3_geom`, `step3_card_num`,
`step3_shell_num`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

/-- `ℓ^{-3·10^{-8}} = (L³)⁻¹` for `L = ℓ^{10^{-8}}`. -/
lemma rpow_neg_three {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) = ((ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 3)⁻¹ := by
  rw [← Real.rpow_mul_natCast hℓ.le, Real.rpow_neg hℓ.le]
  norm_num

/-- `ℓ^{8·10^{-8}} = L⁸`. -/
lemma rpow_eight {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) = (ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 8 := by
  rw [← Real.rpow_mul_natCast hℓ.le]
  norm_num

/-- **Step 3 for the data before the first correction** along one path (case `s₁ = s₀`). -/
theorem step3_before {cstar a b μd hd Cd Cs : ℝ} (hc0 : 0 < cstar) (ha : -2 < a) (hb : b < 2)
    (hDd : DetDampingAt cstar a b μd hd Cd) (hSp : SepAt cstar a b Cs) (hCs : 0 ≤ Cs) {M : ℕ} (hM : 0 < M)
    {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {Cpr qin μ₀ μ E ℓ ℓin Cvol : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H₀.IsHermitian) {g : Λ → ℂ} {j : ℕ}
    (hcl : M8.InitialClauses (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ ℓin Λobs (M8.param E ℓ j) H₀ g)
    (hg : IsUpperSolution H₀ (walkMatrix cf Λ) (M8.startTime ℓin) (M8.param E ℓ j) g)
    (hμ0 : 0 < μ) (hμ₀ : μ₀ < μ) (hμd : μ ≤ μd) (hμC : Cd * μ ≤ 3) (hCpr : 1 ≤ Cpr) (hq : 1 ≤ qin)
    (hℓin : 28 ≤ ℓin) (hhd : 2 * hd ≤ ℓin) (hℓ : ℓin ≤ ℓ) (hℓn : ℓ ≤ n) (hcard : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol)
    (h8R : 8 * M8.radius ℓin ^ 4 ≤ ℓin)
    (hbig : (2 * (2 * Cpr) * qin) ^ qin * (ℓin ^ (Cvol + 1) * ℓin) ≤
      ℓin ^ (qin * (10 : ℝ) ^ (-8 : ℤ)) * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    (hshell : 1440 * 4 ^ 199 * Cs * Real.sqrt (54 * (Cpr * qin)) ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    {s' : ℝ} (tr : Bool) (y : Λ) (hj : j ≤ M8.jFin ℓ ℓin) (hre : (M8.param E ℓ j).re ∈ Set.Icc a b)
    (hs0' : M8.startTime ℓin ≤ s') (hsF : s' ≤ M8.finTime ℓ)
    (hrange : heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hcase : 1 + M8.eta ℓ j - (1 - s' + M8.eta ℓ j) * ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) ≤ M8.startTime ℓin) :
    wMass (orient tr (continuation (walkMatrix cf Λ) (s' - M8.startTime ℓin)
        (xAt H₀ (walkMatrix cf Λ) (M8.startTime ℓin) (M8.param E ℓ j) g))) (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤
      heightLength (1 - s') (M8.eta ℓ j) ^ 2 * (ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) / 2) := by
  set S := walkMatrix cf Λ with hSd
  set s₀ := M8.startTime ℓin with hs₀d
  set z := M8.param E ℓ j with hzd
  set η := M8.eta ℓ j with hηd
  set R := M8.radius ℓin with hRd
  set L := ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) with hLd
  set h := heightLength (1 - s') η with hhd'
  set ht := heightLength (1 - s') 0 with hhtd
  -- numbers
  have hℓ0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓin := by linarith
  have hℓℓ : 1 ≤ ℓ := hℓ1.trans hℓ
  have hcf' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hη : 0 < η := eta_pos (by linarith) j
  have hzim : z.im = η := param_im E ℓ j
  have hz : 0 < z.im := by rw [hzim]; exact hη
  have hz1 : z.im ≤ 1 := by rw [hzim]; exact QD.Lib.M8Shared.eta_le_one hℓℓ (by linarith) hj
  have hη2 : η ≤ 2 * ℓin ^ (-2 : ℝ) := QD.Lib.M8Shared.eta_le hℓ1 hℓ hj
  have hp : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hτ₀ : ℓin ^ (-2 : ℝ) * ℓin ^ 2 = 1 := by
    rw [Real.rpow_neg hℓ0.le, Real.rpow_two]
    field_simp
  have hs₀ : s₀ = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hs₀0 : 0 ≤ s₀ := by
    rw [hs₀]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs₀1 : s₀ < 1 := by rw [hs₀]; linarith
  have hsF1 : M8.finTime ℓ < 1 := by
    have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    unfold M8.finTime
    linarith
  have hs'1 : s' < 1 := hsF.trans_lt hsF1
  have hs'0 : 0 ≤ s' := hs₀0.trans hs0'
  have hL1 : 1 ≤ L := Real.one_le_rpow hℓ1 (by positivity)
  have hR1 : 1 ≤ R := Real.one_le_rpow hℓ1 (by positivity)
  have hℓL : ℓin ≤ ℓin * L := le_mul_of_one_le_right hℓ0.le hL1
  have hRL : R ^ 2 ≤ L := radius_sq_le hℓ1
  -- the geometry of the case
  have hcase' : ℓin ^ (-2 : ℝ) + η ≤ (1 - s' + η) * L ^ 8 := by
    rw [← rpow_eight hℓ0]
    linarith
  have hh2 : h ^ 2 = (1 - s' + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq (by linarith)
  have hht2 : ht ^ 2 = (1 - s')⁻¹ := by
    rw [hhtd, QD.Lib.HeightLength.heightLength_sq (by linarith), add_zero]
  have hh0 : 0 < h := heightLength_pos (by linarith)
  have hht0 : 0 < ht := heightLength_pos (by linarith)
  obtain ⟨hhL, hhht, -⟩ := step3_geom hℓ1 hL1 hτ₀ hη (by linarith) hcase' hh0.le hh2 hht0.le hht2 hrange
  have hhalf : ℓin / 2 ≤ h := half_le_height hℓ0 hs0' hs'1.le hη hη2
  have hℓht : ℓin ≤ ht := ell_le_heightTilde hℓ0 hs0' hs'1
  -- the radii
  set ρ := rad ℓin s' with hρd
  have hρu : (ρ : ℝ) ≤ L ^ 6 * ℓin := by
    have h1 : (ρ : ℝ) ≤ ht * L := Nat.floor_le (by positivity)
    have h2 : ht * L ≤ (h * L) * L := mul_le_mul_of_nonneg_right hrange (by linarith)
    have h3 : (h * L) * L ≤ (L ^ 4 * ℓin * L) * L := by gcongr
    calc (ρ : ℝ) ≤ (L ^ 4 * ℓin * L) * L := h1.trans (h2.trans h3)
      _ = L ^ 6 * ℓin := by ring
  have hρl : ht * L < ρ + 1 := Nat.lt_floor_add_one _
  have hρh : h * L ≤ 2 * ρ := by
    have h1 : h * L ≤ ht * L := mul_le_mul_of_nonneg_right hhht (by linarith)
    have h2 : h ≤ h * L := le_mul_of_one_le_right hh0.le hL1
    linarith
  have hρ7 : ℓin * L - 1 < ρ := by
    have := mul_le_mul_of_nonneg_right hℓht (by linarith : (0 : ℝ) ≤ L)
    linarith
  have hρ2 : 2 ≤ ρ := by
    have : (1 : ℝ) < ρ := by linarith
    exact_mod_cast this
  set r := ρ / 2 - 1 with hrd
  have hra : 2 * (r + 1) ≤ ρ := by omega
  have hr3 : ρ ≤ 2 * r + 3 := by omega
  have hr : ℓin * L / 4 ≤ r := by
    have h1 : (ρ : ℝ) ≤ 2 * r + 3 := by exact_mod_cast hr3
    linarith
  -- the separation bound for `𝒴_{s'-s₀}(X₀)`
  obtain ⟨a0, ha0⟩ := hΛ
  have hH₀ : hd ≤ heightLength (1 - s₀) z.im := by
    rw [hzim]
    have := half_le_height hℓ0 hs₀.ge hs₀1.le hη hη2
    linarith
  have hd1 : distFromWalk S (cellAverage 𝒢) s₀ z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent H₀ S s₀ z g) (shiftedResolvent H₀ S s₀ z g)ᴴ) <
      ENNReal.ofReal μ := lt_of_le_of_lt hcl.2.1 ((ENNReal.ofReal_lt_ofReal_iff hμ0).2 hμ₀)
  have herr₀ := fun i => (hcl.2.2.2.2 i).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  obtain ⟨-, hXK, herr'⟩ := hDd n Λ ⟨a0, ha0⟩ cf hcf hdeg 𝒢 M hM _ hH z hz hre μ hμ0.le hμd s₀ hs₀0 hs₀1
    hH₀ g hg hd1 herr₀ s' hs0' hs'1.le
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf' hdeg
  have hA : max (-a) b < 2 := max_lt (by linarith) hb
  have hreA : |z.re| ≤ max (-a) b :=
    abs_le.2 ⟨((neg_le_neg (le_max_left (-a) b)).trans_eq (neg_neg a)).trans hre.1, hre.2.trans (le_max_right _ _)⟩
  have hY4 := opNorm_le_of_sub hSn hA hreA hz hz1 hs'0 hs'1.le
    (hXK.trans (mul_le_mul_of_nonneg_right hμC (sq_nonneg _)))
  have hh'ℓ : heightLength (1 - s') z.im ≤ n := by
    rw [hzim]
    exact (height_le_ell (by linarith) (by linarith) (inv_sq_le_eta (by linarith) j)).trans hℓn
  have hsep := hSp n Λ ⟨a0, ha0⟩ cf hcf hdeg z s' hs'0 hs'1.le hz hz1 hre _ hh'ℓ hY4 herr'
  -- Step 3 and the numerics
  have hK : 1 ≤ Cpr * qin * ℓin := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpr hq) hℓ1
  have hset := step3_far_set hcf' hdeg ha0 hM hH hs₀0 hs0' hs'1 hg hR1 hcl.1 hK hq y (r := r) (ρ := ρ) (by omega)
    hra (fun x => Finset.le_sup (f := fun x : Λ => supDist x.1 y.1) (Finset.mem_univ x)) hCs hsep tr
  rw [hzim] at hset
  have hδ1 : s' - s₀ ≤ 1 := by linarith
  have hδℓ : (s' - s₀) * ℓin ^ 2 ≤ 1 := by
    rw [← hτ₀]
    exact mul_le_mul_of_nonneg_right (by rw [hs₀]; linarith) (sq_nonneg _)
  have e1 : R ^ 4 / ((1 - s₀) - (s' - s₀) + η) = R ^ 4 * h ^ 2 := by
    rw [show (1 - s₀) - (s' - s₀) + η = 1 - s' + η by ring, div_eq_mul_inv, ← hh2]
  have e2 : Real.sqrt (54 * (Cpr * qin * ℓin)) = Real.sqrt (54 * (Cpr * qin)) * Real.sqrt ℓin := by
    rw [show 54 * (Cpr * qin * ℓin) = 54 * (Cpr * qin) * ℓin by ring, Real.sqrt_mul (by positivity)]
  rw [e1, e2] at hset
  have hcn := step3_card_num (Cvol := Cvol) (N := Fintype.card Λ) (δ := s' - s₀) (h := h) hℓ1 (by linarith) (by linarith) hr
    (Nat.cast_nonneg _) hcard hR1 (hRL.trans ((le_self_pow₀ hL1 (by norm_num)).trans (L_pow_ten_le hℓ1))) h8R (by linarith) hδ1 hbig
  have hsn := step3_shell_num hℓ1 hL1 hRL hCs (Real.sqrt_nonneg _) (by linarith) hδℓ hh0 hhL hρu hρh hshell
  rw [← rpow_neg_three hℓ0] at hsn
  unfold xAt
  linarith

end QD.M8Tail
