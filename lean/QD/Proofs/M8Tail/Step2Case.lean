module

public import QD.Proofs.M8Tail.Step2Set
public import QD.Proofs.M8Tail.Step2CaseNum
public import QD.Proofs.M8Tail.Step4Bad
public import QD.Proofs.M8Tail.RowJump
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.M8Shared

/-!
# Step 2 of Lemma 13.9 along one path: the case `s₁ > s₀`

"Suppose `h(s')/h(s₁) = ℓ_in^{4·10^{-8}}`. [...] The sum is at most `CR⁴ℓ_in^{(6-198.5)·10^{-8}}`."

`step2_case`: at `s' ≤ s_fin` with `s₁ = stepStart ℓ_in η_j s' > s₀` (so `1 - s₁ + η = ℓ_in^{8·10^{-8}}(1 - s' + η)` and
`s₁ < s'`), the right side of `s₁` reached and unstopped, the first clause of `DetTail` holds for every upper solution `g₁` at
the right value of `s₁`. It applies `step2_set` with:
* `H = comparisonPath s₁` (Hermitian: `isHermitian_comparisonPath`, `isHermitian_ytilde`), `G₀` the resolvent of `Ĥ_{s₀}` at
  `g₀ j` (crude bounds of `InitialEstimate` by `initial_clauses`);
* `hd1`, `hd3`, `hJ` from `UnstoppedRight s₁` (its `g` is `g₁` by `upperSolution_unique`), `bb = ℓ_in^{-0.01}` (`bb_facts`);
* `hcol` from `ColumnAt` (`Λ` a cube, `h(s₁) ≤ ℓ ≤ n`);
* `hsep` from `SepAt` at `t = s'` for `X̄_{s'}`, whose `‖X̄_{s'}‖ ≤ 4h(s')²` (`opNorm_le_of_sub`, `C_dμ ≤ 3`) and errors come from
  `DetDampingAt` (clause (ii) at `s₁`: `h̃(s₁) ≤ 2h(s₁)` by `tilde_le_two`; `hd ≤ ℓ_in/2 ≤ h(s₁)` by `half_le_height`);
and then `step2_num_case`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

/-- **Step 2 along one path, case `s₁ > s₀`** (proof of Lemma 13.9). -/
theorem step2_case {cstar a b μd hd Cd Cs Cw : ℝ} (hc0 : 0 < cstar) (ha : -2 < a) (hb : b < 2)
    (hDd : DetDampingAt cstar a b μd hd Cd) (hSp : SepAt cstar a b Cs) (hCo : ColumnAt cstar a b 1 1 Cw)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) {M : ℕ} (hM : 0 < M) {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n)
    {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {Cpr qin μ₀ μ E ℓ ℓin Cvol c₁ C₁ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ}
    (hμ0 : 0 < μ) (hμd : μ ≤ μd) (hμC : Cd * μ ≤ 3) (hμ2 : μ ≤ 1 / 2) (hq : 1 ≤ qStar) (hCvol : 0 ≤ Cvol)
    (hℓin : 28 ≤ ℓin) (hRl : 2304 ≤ M8.radius ℓin) (hlog : 2 * Cvol * Real.log ℓin + 2 ≤ M8.radius ℓin)
    (hK : 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) + 1 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hbb : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10) (hhd : 2 * hd ≤ ℓin)
    (hℓ : ℓin ≤ ℓ) (hℓC : ℓ ^ 2 ≤ ℓin ^ Cvol) (hℓn : ℓ ≤ n)
    {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hHhat : ∀ u, (Hhat u).IsHermitian)
    (hrule : M8.IsCorrectionRule (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ Hhat Hdot
      Ytilde g₀)
    {s' : ℝ} {j : ℕ} (tr : Bool) (y : Λ) (hsF : s' ≤ M8.finTime ℓ) (hj : j ≤ M8.jFin ℓ ℓin)
    (hre : (M8.param E ℓ j).re ∈ Set.Icc a b) (hcase : M8.startTime ℓin < stepStart ℓin (M8.eta ℓ j) s')
    (hreach : M8.IsReachedRight (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
      (stepStart ℓin (M8.eta ℓ j) s'))
    (hun : M8.UnstoppedRight (walkMatrix cf Λ) (cellAverage 𝒢) E ℓ ℓin μ qpol qStar Hhat Ytilde g₀
      (stepStart ℓin (M8.eta ℓ j) s'))
    {g₁ : Λ → ℂ} (hg₁ : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s'))
      (walkMatrix cf Λ) (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁) :
    (heightLength (1 - s') (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (continuation (walkMatrix cf Λ) (s' - stepStart ℓin (M8.eta ℓ j) s')
          (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s')) (walkMatrix cf Λ)
            (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁))) (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  set S := walkMatrix cf Λ with hSd
  set s₁ := stepStart ℓin (M8.eta ℓ j) s' with hs₁d
  set z := M8.param E ℓ j with hzd
  set η := M8.eta ℓ j with hηd
  set R := M8.radius ℓin with hRd
  set Lp := ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) with hLpd
  -- numbers
  have hℓ0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓin := by linarith
  have hℓℓ : 1 ≤ ℓ := hℓ1.trans hℓ
  have hcf' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hη : 0 < η := eta_pos (by linarith) j
  have hzim : z.im = η := param_im E ℓ j
  have hz : 0 < z.im := by rw [hzim]; exact hη
  have hz1 : z.im ≤ 1 := by rw [hzim]; exact QD.Lib.M8Shared.eta_le_one hℓℓ hℓin hj
  have hη2 : η ≤ 2 * ℓin ^ (-2 : ℝ) := QD.Lib.M8Shared.eta_le hℓ1 hℓ hj
  have hsF1 : M8.finTime ℓ < 1 := by
    have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    unfold M8.finTime
    linarith
  have hs'1 : s' < 1 := hsF.trans_lt hsF1
  have hs₀ : M8.startTime ℓin = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hs₀0 : 0 ≤ M8.startTime ℓin := by
    rw [hs₀]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs₀1 : M8.startTime ℓin ≤ 1 := by
    rw [hs₀]
    linarith [Real.rpow_nonneg hℓ0.le (-2 : ℝ)]
  have hX : M8.startTime ℓin < 1 + η - (1 - s' + η) * Lp := by
    rcases lt_max_iff.1 hcase with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs₁e : s₁ = 1 + η - (1 - s' + η) * Lp := max_eq_right hX.le
  have hRL : R ≤ Lp := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hrel : 1 - s₁ + η = Lp * (1 - s' + η) := by rw [hs₁e]; ring
  have hss : s₁ < s' := by
    have : 1 < Lp := by linarith
    linarith [mul_lt_mul_of_pos_right this (show 0 < 1 - s' + η by linarith)]
  have hs₁0 : 0 ≤ s₁ := (hs₀0.trans hX.le).trans_eq hs₁e.symm
  have hs₁1 : s₁ < 1 := hss.trans hs'1
  have hs'0 : 0 ≤ s' := hs₁0.trans hss.le
  have h3τ : η ≤ 3 * (1 - s₁) := by
    linarith [mul_le_mul_of_nonneg_left (show η ≤ 1 - s' + η by linarith) (show (0 : ℝ) ≤ Lp by linarith),
      mul_le_mul_of_nonneg_right (hRl.trans hRL) hη.le]
  have hh₁ : ℓin / 2 ≤ heightLength (1 - s₁) η :=
    half_le_height hℓ0 (hX.le.trans_eq hs₁e.symm) hs₁1.le hη hη2
  have hh'ℓ : heightLength (1 - s') η ≤ ℓ := height_le_ell (by linarith) (by linarith) (inv_sq_le_eta (by linarith) j)
  have hh₁h' : heightLength (1 - s₁) η ≤ heightLength (1 - s') η := heightLength_anti (by linarith) (by linarith)
  -- the input at `s₁` and the clauses
  have hH : (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁).IsHermitian :=
    QD.Lib.M8Stretch.isHermitian_comparisonPath hℓ1 hHhat (fun s hs => isHermitian_ytilde hrule hs) s₁
  obtain ⟨g, hg, hd1, -, hd3, hd2, hJ, -, -⟩ := hun j hj
  obtain rfl : g = g₁ := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf' hdeg hs₁0 hs₁1.le hg hg₁
  have hcl := initial_clauses hM hcf' hdeg (hHhat _) hs₀0 hs₀1 hreach.1.1 hreach.1.2.1 hj
  have hlohi := hcl.1.2.1
  have hg₀' := (hreach.1.2.1 j hj).2.1.2
  obtain ⟨hbb1, hbb2⟩ := bb_facts (by linarith) hbb
  -- the walk column bound
  obtain ⟨a0, ha0⟩ := hΛ
  have hn1 : (1 : ℝ) ≤ n := hℓℓ.trans hℓn
  have hside : ∀ i, boxSide (fun i => a0 i + 1) (fun i => a0 i + (n : ℤ)) i = n := fun i => by
    simp only [boxSide]
    ring
  have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
  have hcol := hCo Λ _ _ n (fun i => show a0 i + 1 ≤ a0 i + (n : ℤ) by linarith) ha0
    (fun i => (hside i).le) (fun i => by rw [hside i, one_mul]; exact_mod_cast le_rfl) cf hcf hdeg z s₁ hre hz hz1
    hs₁0 hs₁1.le (by rw [hzim, one_mul]; linarith)
  -- the deterministic continuation and the separation bound at `s'`
  have herr₁ : ∀ i, displacementError (1 - s₁) z.im i (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁)
      S s₁ z g) (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁) S s₁ z g)ᴴ)
      (walkKernel S s₁ (scStieltjes z) (scStieltjes (conj z))) ≤ 1 := fun i =>
    (hd2 (by rw [hzim]; exact tilde_le_two (by linarith) hη.le h3τ) i).le
  obtain ⟨-, hXK, herr'⟩ := hDd n Λ ⟨a0, ha0⟩ cf hcf hdeg 𝒢 M hM _ hH z hz hre μ hμ0.le hμd s₁ hs₁0 hs₁1
    (by rw [hzim]; linarith) g hg hd1 herr₁ s' hss.le hs'1.le
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf' hdeg
  have hA : max (-a) b < 2 := max_lt (by linarith) hb
  have hreA : |z.re| ≤ max (-a) b :=
    abs_le.2 ⟨((neg_le_neg (le_max_left (-a) b)).trans_eq (neg_neg a)).trans hre.1, hre.2.trans (le_max_right _ _)⟩
  have hY4 := opNorm_le_of_sub hSn hA hreA hz hz1 hs'0 hs'1.le
    (hXK.trans (mul_le_mul_of_nonneg_right hμC (sq_nonneg _)))
  have hsep := hSp n Λ ⟨a0, ha0⟩ cf hcf hdeg z s' hs'0 hs'1.le hz hz1 hre _ (by rw [hzim]; linarith) hY4 herr'
  -- Step 2 and the numerics
  have hRt : R ≤ heightLength (1 - s') 0 :=
    (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (10 : ℝ) ^ (-16 : ℤ) ≤ 1)).trans_eq (Real.rpow_one ℓin)
      |>.trans (ell_le_heightTilde hℓ0 ((hX.le.trans_eq hs₁e.symm).trans hss.le) hs'1)
  have hhC : heightLength (1 - s') η ^ 2 ≤ ℓin ^ Cvol :=
    (pow_le_pow_left₀ (heightLength_pos (by linarith)).le hh'ℓ 2).trans hℓC
  obtain ⟨⟨hb0, hab, hρ1⟩, hnum⟩ := step2_num_case (q := qStar) (μ := μ) hℓ1 hRl hlog hK hCs hCw hCvol hss.le hs'1 hη
    hrel (by linarith) hq hμ0.le hμ2 hhC hRt rfl rfl rfl
  have hset := step2_set hcf' hdeg ha0 hM hH hs₁0 hss.le hs'1 hg rfl hg₀' (by linarith) (fun x => (hlohi x).1)
    (fun x => (hlohi x).2) hd3 hbb1 hbb2 (by linarith) hd1 hJ (Nat.le_add_right _ _)
    (by rw [jumpDen_self hℓ0]; have := heightLength_pos (τ := 1 - s₁) (η := 0) (by linarith); positivity) rfl hCw
    hcol y hb0 hρ1 hab (fun x => Finset.le_sup (f := fun x : Λ => supDist x.1 y.1) (Finset.mem_univ x)) hCs hsep tr
  rw [hzim] at hset
  have hh0 : 0 < heightLength (1 - s') η ^ 2 := pow_pos (heightLength_pos (by linarith)) 2
  rw [inv_mul_le_iff₀ hh0, mul_comm]
  exact hset.trans hnum

end QD.M8Tail
