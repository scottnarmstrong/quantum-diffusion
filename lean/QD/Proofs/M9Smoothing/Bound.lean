module

public import QD.Proofs.M9Smoothing.Forms
public import QD.Proofs.M9Smoothing.Blocks

/-!
# The sum of the squares of the replacement differences

"In (14.17) take the supremum in `f'` using (14.14) for the changed solution. The unchanged `w` is common to all
groups. Its energies sum to at most a constant by bounded overlap. Repeating for the transposes gives
`‖∑_Ω (Y - Y^{(Ω)})²‖ ≤ C J₊^{-5γ₂}`" (proof of Lemma 14.12).
-/

@[expose] public section

open Matrix QD.Lib.Smooth QD.Lib.RelNormForms QD.Lib.CubeBlocks
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

variable {a : Fin 3 → ℤ} {n L : ℕ} {S : Matrix (cube a n) (cube a n) ℝ} {J b η δ e cstar : ℝ}

/-- The standing assumptions of the estimate. -/
structure Frame (S : Matrix (cube a n) (cube a n) ℝ) (L : ℕ) (b η cstar : ℝ) : Prop where
  walk : IsWalk S
  cs0 : 0 < cstar
  cs1 : cstar ≤ 1
  bond : ∀ p ∈ bonds (cube a n), cstar ≤ S p.1 p.2 ∧ S p.1 p.2 ≤ 1 / 2
  b0 : 0 < b
  bh : b ≤ 1 / 2
  eta : η ≤ 1 / 2
  L0 : 0 < L
  Ln : L ≤ n

/-- The localization of the changes made by the replacement of the block `Q`. -/
def Loc (J δ : ℝ) (Q : Finset (Fin 3 → ℤ)) (T C T' C' : Matrix (cube a n) (cube a n) ℂ) : Prop :=
  IsLocalizedWithin (enlargeSites (cube a n) Q (J ^ (8 : ℝ))) δ (formP T - formP T') ∧
    IsLocalizedWithin (enlargeSites (cube a n) Q (J ^ (8 : ℝ))) δ (C - C')

lemma localized_transpose {Λ A : Finset (Fin 3 → ℤ)} {ε : ℝ} {Y : Matrix Λ Λ ℂ} (h : IsLocalizedWithin A ε Y) :
    IsLocalizedWithin A ε Yᵀ := by
  unfold IsLocalizedWithin at *
  have e : Yᵀ - restrictSites A Yᵀ = (Y - restrictSites A Y)ᵀ := by
    ext x y
    simp only [Matrix.sub_apply, transpose_apply, restrictSites, of_apply, and_comm]
  rw [e]
  change ‖(Y - restrictSites A Y)ᵀ‖ ≤ ε
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (le_of_eq_of_le (Matrix.cstar_norm_def _) h)

lemma coercive_of {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (hb0 : 0 < b)
    (hbh : b ≤ 1 / 2) (hη : η ≤ 1 / 2) {T C : Matrix Λ Λ ℂ} (hd : IsData S J η T C) {f w : Λ → ℂ}
    (hf : QD.Lib.Smooth.sq f = 1) (heq : smoothingW b (formP T) C *ᵥ w = (Real.sqrt b : ℂ) • f) :
    b * QD.Lib.Smooth.sq w + formLen (phi J S) w ^ 2 ≤ 16 := by
  have hC : phi J S + (C - phi J S) = C := add_sub_cancel _ _
  exact coercive hS J (Y := C - phi J S) hb0 hbh hd.1 hd.2.1 hη hd.2.2.1 (by rwa [hC]) hf

lemma localEnergy_mono {Λ Q Q' : Finset (Fin 3 → ℤ)} (h : Q ⊆ Q') {J b : ℝ} (hb : 0 ≤ b) (S : Matrix Λ Λ ℝ)
    (w : Λ → ℂ) : localEnergy J b S w Q ≤ localEnergy J b S w Q' := by
  unfold localEnergy
  exact add_le_add (add_le_add (siteNormSqOn_mono h _) (mul_le_mul_of_nonneg_left (siteNormSqOn_mono h _) hb))
    (mul_le_mul_of_nonneg_left (gradNormSqOn_mono h _) (sq_nonneg _))

/-- A sum over sets of overlap at most `m` of sums of nonnegative numbers. -/
lemma sum_sum_filter_le {α β : Type*} (t : Finset β) (s : Finset α) (R : β → α → Prop) [∀ i, DecidablePred (R i)]
    {m : ℕ} (hm : ∀ x ∈ s, (t.filter fun i => R i x).card ≤ m) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ i ∈ t, ∑ x ∈ s.filter (R i), g x ≤ m * ∑ x ∈ s, g x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm x hx) (hg x)

/-- "Its energies sum to at most a constant by bounded overlap." -/
lemma sum_localEnergy_le (h : Frame S L b η cstar) (J : ℝ) (w : cube a n → ℂ) :
    ∑ Q ∈ (blocks a n L).parts, localEnergy J b S w (boxAbout (cube a n) (center Q) (6 * L)) ≤
      15 ^ 3 * localEnergy J b S w (cube a n) := by
  set t := (blocks a n L).parts with ht
  set B := fun Q => boxAbout (cube a n) (center Q) (6 * (L : ℝ)) with hB
  have hov : ∀ x : cube a n, (t.filter fun Q => x.1 ∈ B Q).card ≤ 15 ^ 3 := by
    intro x
    refine le_trans (Finset.card_le_card fun Q hQ => ?_) (card_overlap_le h.L0 h.Ln x.2)
    rw [Finset.mem_filter] at hQ ⊢
    refine ⟨hQ.1, ?_⟩
    have h1 := supDist_le_of_mem hQ.2
    exact_mod_cast h1
  have hsite : ∀ v : cube a n → ℂ, ∑ Q ∈ t, siteNormSqOn (B Q) v ≤ 15 ^ 3 * siteNormSqOn (cube a n) v := by
    intro v
    have e : siteNormSqOn (cube a n) v = ∑ x : cube a n, ‖v x‖ ^ 2 := siteNormSqOn_all v
    rw [e]
    exact_mod_cast sum_sum_filter_le t Finset.univ (fun Q (x : cube a n) => x.1 ∈ B Q) (m := 15 ^ 3)
      (fun x _ => hov x) (g := fun x => ‖v x‖ ^ 2) fun x => sq_nonneg _
  have hgrad : ∀ v : cube a n → ℂ, ∑ Q ∈ t, gradNormSqOn (B Q) v ≤ 15 ^ 3 * gradNormSqOn (cube a n) v := by
    intro v
    simp only [gradNormSqOn_eq_bonds]
    have e : (bonds (cube a n)).filter (fun p => p.1.1 ∈ cube a n ∧ p.2.1 ∈ cube a n) = bonds (cube a n) :=
      Finset.filter_true_of_mem fun p _ => ⟨p.1.2, p.2.2⟩
    rw [e]
    have h1 := sum_sum_filter_le t (bonds (cube a n)) (fun Q p => p.1.1 ∈ B Q ∧ p.2.1 ∈ B Q) (m := 15 ^ 3)
      (fun p _ => le_trans (Finset.card_le_card fun Q hQ => by
        rw [Finset.mem_filter] at hQ ⊢
        exact ⟨hQ.1, hQ.2.1⟩) (hov p.1)) (g := fun p => ‖v p.2 - v p.1‖ ^ 2) fun p => sq_nonneg _
    exact_mod_cast h1
  unfold localEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add]
  refine add_le_add (add_le_add (hsite _) ?_) ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hsite _) h.b0.le
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgrad _) (sq_nonneg _)

lemma sq_smul_real (r : ℝ) (v : cube a n → ℂ) : QD.Lib.Smooth.sq ((r : ℂ) • v) = r ^ 2 * QD.Lib.Smooth.sq v := by
  unfold QD.Lib.Smooth.sq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma star_dot_self_eq (v : cube a n → ℂ) : star v ⬝ᵥ v = (QD.Lib.Smooth.sq v : ℂ) := by
  rw [QD.Lib.MatrixBasics.star_dotProduct_self]
  rfl

/-- The identity `f'^*(Ψ' - Ψ) f = w̃^*(𝒲 - 𝒲') w`. -/
lemma psi_diff_identity {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {b : ℝ} (hb : 0 ≤ b) {W W' : Matrix Λ Λ ℂ}
    (hW : IsUnit W) (hW' : IsUnit W') (hr : IsRealM W') {f f' u v : Λ → ℂ} (hu : u = (Real.sqrt b : ℂ) • (W⁻¹ *ᵥ f))
    (hv : W'ᵀ *ᵥ v = (Real.sqrt b : ℂ) • f') :
    star v ⬝ᵥ ((W - W') *ᵥ u) = star f' ⬝ᵥ ((smoothingPsi b W' - smoothingPsi b W) *ᵥ f) := by
  have hWd := (isUnit_iff_isUnit_det _).1 hW
  have hWd' := (isUnit_iff_isUnit_det _).1 hW'
  have hs : (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) = b := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  have hWu : W *ᵥ u = (Real.sqrt b : ℂ) • f := by
    rw [hu, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hWd, one_mulVec]
  have hrt : ∀ i j, conj (W' i j) = W' i j := fun i j => Complex.conj_eq_iff_im.2 (isRealM_iff.1 hr i j)
  have h1 : star v ᵥ* W' = (Real.sqrt b : ℂ) • star f' := by
    funext j
    have h := congrArg conj (congrFun hv j)
    simp only [mulVec, dotProduct, transpose_apply, map_sum, map_mul, Pi.smul_apply, smul_eq_mul,
      Complex.conj_ofReal, hrt] at h
    simp only [vecMul, dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.star_def]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : star v = (Real.sqrt b : ℂ) • (star f' ᵥ* W'⁻¹) := by
    rw [← smul_vecMul, ← h1, vecMul_vecMul, mul_nonsing_inv _ hWd', vecMul_one]
  rw [sub_mulVec, dotProduct_sub, hWu, dotProduct_mulVec (star v) W', h1, sub_mulVec, dotProduct_sub]
  congr 1
  · rw [h2, dotProduct_smul, smul_dotProduct, ← dotProduct_mulVec, smul_smul, hs, smoothingPsi, smul_mulVec,
      dotProduct_smul]
  · rw [hu, smul_dotProduct, dotProduct_smul, smul_smul, hs, smoothingPsi, smul_mulVec, dotProduct_smul]

/-- The replacement estimate with the supremum in `f'` taken. -/
lemma sq_psi_diff_le (h : Frame S L b η cstar) {T C T' C' : Matrix (cube a n) (cube a n) ℂ}
    (hd : IsData S J η T C) (hd' : IsData S J η T' C') (hT' : IsRealM T') (hC' : IsRealM C')
    {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ (blocks a n L).parts) (hJL : J ^ (8 : ℝ) ≤ L)
    (hloc : Loc J δ Q T C T' C') (hδ : 0 ≤ δ)
    (hen : ∀ f' v : cube a n → ℂ, QD.Lib.Smooth.sq f' = 1 →
      (smoothingW b (formP T') C')ᵀ *ᵥ v = (Real.sqrt b : ℂ) • f' →
      localEnergy J b S v (boxAbout (cube a n) (center Q) (6 * L)) ≤ e)
    {f : cube a n → ℂ} (hf : QD.Lib.Smooth.sq f = 1) :
    QD.Lib.Smooth.sq ((smoothingPsi b (smoothingW b (formP T') C') - smoothingPsi b (smoothingW b (formP T) C)) *ᵥ f) ≤
      (5 * 10 ^ 7 * √e * √(localEnergy J b S ((Real.sqrt b : ℂ) • ((smoothingW b (formP T) C)⁻¹ *ᵥ f))
          (boxAbout (cube a n) (center Q) (6 * L))) +
        δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b)) ^ 2 := by
  set W := smoothingW b (formP T) C with hWdef
  set W' := smoothingW b (formP T') C' with hW'def
  set u := (Real.sqrt b : ℂ) • (W⁻¹ *ᵥ f) with hudef
  set hh := (smoothingPsi b W' - smoothingPsi b W) *ᵥ f with hhdef
  set r := √(QD.Lib.Smooth.sq hh) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsqr : QD.Lib.Smooth.sq hh = r ^ 2 := (Real.sq_sqrt (sq_nonneg' _)).symm
  have hRHS : 0 ≤ 5 * 10 ^ 7 * √e * √(localEnergy J b S u (boxAbout (cube a n) (center Q) (6 * L))) +
      δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg hδ (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h.b0.le)))
  rw [hsqr]
  refine pow_le_pow_left₀ r0 ?_ 2
  rcases r0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hRHS
  obtain ⟨hWu, -⟩ := isUnit_W_and_norm_psi h.walk J h.b0 h.bh h.eta hd
  obtain ⟨hWu', -⟩ := isUnit_W_and_norm_psi h.walk J h.b0 h.bh h.eta hd'
  rw [← hWdef] at hWu
  rw [← hW'def] at hWu'
  have hWr : IsRealM W' := by
    rw [hW'def, smoothingW, formP]
    exact ((hT'.transpose.mul hT').smul b).add (hC'.smul (1 - b))
  set f' := ((r⁻¹ : ℝ) : ℂ) • hh with hf'
  have hsf : QD.Lib.Smooth.sq f' = 1 := by
    rw [hf', sq_smul_real, hsqr, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0.ne')]
  set v := (W'ᵀ)⁻¹ *ᵥ ((Real.sqrt b : ℂ) • f') with hvdef
  have hv : W'ᵀ *ᵥ v = (Real.sqrt b : ℂ) • f' := by
    have hd : IsUnit (W'ᵀ).det := by
      rw [det_transpose]
      exact (isUnit_iff_isUnit_det _).1 hWu'
    rw [hvdef, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have hid := psi_diff_identity h.b0.le hWu hWu' hWr (f := f) (f' := f') hudef hv
  have hval : star f' ⬝ᵥ hh = (r : ℂ) := by
    have e1 : star f' = ((r⁻¹ : ℝ) : ℂ) • star hh := by
      rw [hf', star_smul, Complex.star_def, Complex.conj_ofReal]
    rw [e1, smul_dotProduct, star_dot_self_eq, hsqr, smul_eq_mul, ← Complex.ofReal_mul, pow_two,
      inv_mul_cancel_left₀ h0.ne']
  have hrn : r = ‖star v ⬝ᵥ ((W - W') *ᵥ u)‖ := by
    rw [hid, ← hhdef, hval, Complex.norm_real, Real.norm_of_nonneg r0]
  -- the energies
  have hWu_eq : W *ᵥ u = (Real.sqrt b : ℂ) • f := by
    rw [hudef, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hWu), one_mulVec]
  have hcu := coercive_of h.walk J h.b0 h.bh h.eta hd hf hWu_eq
  have hW't : W'ᵀ = smoothingW b (formP T') C'ᵀ := smoothingW_transpose b T' C'
  have hcv := coercive_of h.walk J h.b0 h.bh h.eta (isData_transpose h.walk hd') hsf (w := v) (by rw [← hW't]; exact hv)
  have hbu : b * QD.Lib.Smooth.sq u ≤ 16 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hcu
  have hbv : b * QD.Lib.Smooth.sq v ≤ 16 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hcv
  have hEv := hen f' v hsf hv
  -- the cutoff
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast h.L0
  have hL0 : (0 : ℝ) < L := by linarith
  have hcm : center Q ∈ cube a n := (blocks a n L).le hQ (center_mem hQ)
  set x : cube a n := ⟨center Q, hcm⟩ with hx
  set χ : cube a n → ℝ := cut 4 (L : ℝ) x with hχdef
  have henl : ∀ y : cube a n, y.1 ∈ enlargeSites (cube a n) Q (J ^ (8 : ℝ)) → (supDist x.1 y.1 : ℝ) ≤ 3 * L := by
    intro y hy
    rw [enlargeSites, Finset.mem_filter] at hy
    obtain ⟨-, z, hz, hzy⟩ := hy
    have h1 := supDist_center_le h.L0 h.Ln hQ hz
    have h2 := QD.Lib.Walk.supDist_triangle (center Q) z y.1
    have h3 : (supDist (center Q) y.1 : ℝ) ≤ supDist (center Q) z + supDist z y.1 := by exact_mod_cast h2
    have h4 : (supDist (center Q) z : ℝ) ≤ 2 * L := by exact_mod_cast h1
    change (supDist (center Q) y.1 : ℝ) ≤ 3 * L
    linarith
  have hsub : enlargeSites (cube a n) Q (J ^ (8 : ℝ)) ⊆ boxAbout (cube a n) x.1 (6 * L) := by
    intro y hy
    have hyc : y ∈ cube a n := (Finset.mem_filter.1 hy).1
    have h1 := henl ⟨y, hyc⟩ hy
    exact mem_of_supDist_le (x := x) (y := ⟨y, hyc⟩) (le_trans h1 (by linarith))
  have hne : Nonempty (cube a n) := ⟨x⟩
  have hmain := replacement_le (a := a) (n := n) rfl h.walk (fun p hp => (h.bond p hp).2) J (b := b) (η := η)
    (r := (L : ℝ)) (δ := δ) h.b0.le (h.bh.trans (by norm_num)) h.eta hL1 hd hd' (Q := enlargeSites (cube a n) Q (J ^ (8 : ℝ)))
    x hloc.1 hloc.2 (χ := χ) (fun y => cut_nonneg _ _ _ _) (fun y => cut_le_one _ _ _ _)
    (fun p hp => cut_lipschitz 4 hL0 x hp)
    (fun y hy => le_trans (lt_of_cut_ne_zero hL0 hy).le (by linarith))
    (fun y hy => cut_eq_one hL0 (le_trans (henl y hy) (by linarith))) hsub u v hbu hbv
  rw [← hWdef, ← hW'def, ← hrn] at hmain
  refine hmain.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEv) (by norm_num))
      (Real.sqrt_nonneg _)
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hδ
    have hsuv : √(QD.Lib.Smooth.sq u) * √(QD.Lib.Smooth.sq v) ≤ 16 / b := by
      have h1 : QD.Lib.Smooth.sq u ≤ 16 / b := by
        rw [le_div_iff₀ h.b0, mul_comm]
        exact hbu
      have h2 : QD.Lib.Smooth.sq v ≤ 16 / b := by
        rw [le_div_iff₀ h.b0, mul_comm]
        exact hbv
      have h3 := mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (div_nonneg (by norm_num) h.b0.le)] at h3
    have h4 := mul_le_mul_of_nonneg_left hsuv
      (show (0 : ℝ) ≤ 2 * (1 + (cube a n).card) ^ 2 from mul_nonneg zero_le_two (sq_nonneg _))
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq (by ring)))

/-- The sum over the blocks of the squares of `(Ψ^{(Q)} - Ψ) f`. -/
lemma sum_sq_psi_diff_le (h : Frame S L b η cstar) {T C : Matrix (cube a n) (cube a n) ℂ}
    (hd : IsData S J η T C) (hJL : J ^ (8 : ℝ) ≤ L) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (T' C' : Finset (Fin 3 → ℤ) → Matrix (cube a n) (cube a n) ℂ)
    (hd' : ∀ Q ∈ (blocks a n L).parts, IsData S J η (T' Q) (C' Q) ∧ IsRealM (T' Q) ∧ IsRealM (C' Q) ∧
      Loc J δ Q T C (T' Q) (C' Q) ∧ ∀ f' v : cube a n → ℂ, QD.Lib.Smooth.sq f' = 1 →
        (smoothingW b (formP (T' Q)) (C' Q))ᵀ *ᵥ v = (Real.sqrt b : ℂ) • f' →
        localEnergy J b S v (boxAbout (cube a n) (center Q) (6 * L)) ≤ e)
    {f : cube a n → ℂ} (hf : QD.Lib.Smooth.sq f = 1) :
    ∑ Q ∈ (blocks a n L).parts, QD.Lib.Smooth.sq ((smoothingPsi b (smoothingW b (formP (T' Q)) (C' Q)) -
        smoothingPsi b (smoothingW b (formP T) C)) *ᵥ f) ≤
      2 * (5 * 10 ^ 7) ^ 2 * e * (15 ^ 3 * (16 / cstar)) +
        2 * (blocks a n L).parts.card * (δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b)) ^ 2 := by
  set u := (Real.sqrt b : ℂ) • ((smoothingW b (formP T) C)⁻¹ *ᵥ f) with hu
  set tail := δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b) with htail
  set Eu := fun Q => localEnergy J b S u (boxAbout (cube a n) (center Q) (6 * (L : ℝ))) with hEu
  have hE0 : ∀ Q, 0 ≤ Eu Q := fun Q => by
    have h1 := siteNormSqOn_nonneg (Λ := cube a n) (boxAbout (cube a n) (center Q) (6 * (L : ℝ)))
      (u - smoothedPotential J S u)
    have h2 := siteNormSqOn_nonneg (Λ := cube a n) (boxAbout (cube a n) (center Q) (6 * (L : ℝ))) u
    have h3 := gradNormSqOn_nonneg (Λ := cube a n) (boxAbout (cube a n) (center Q) (6 * (L : ℝ)))
      (smoothedPotential J S u)
    exact add_nonneg (add_nonneg h1 (mul_nonneg h.b0.le h2)) (mul_nonneg (sq_nonneg _) h3)
  have h1 : ∀ Q ∈ (blocks a n L).parts, QD.Lib.Smooth.sq ((smoothingPsi b (smoothingW b (formP (T' Q)) (C' Q)) -
      smoothingPsi b (smoothingW b (formP T) C)) *ᵥ f) ≤ 2 * (5 * 10 ^ 7) ^ 2 * e * Eu Q + 2 * tail ^ 2 := by
    intro Q hQ
    obtain ⟨q1, q2, q3, q4, q5⟩ := hd' Q hQ
    refine (sq_psi_diff_le h hd q1 q2 q3 hQ hJL q4 hδ q5 hf).trans ?_
    rw [← hu, ← htail]
    refine add_sq_le.trans ?_
    have hE : (5 * 10 ^ 7 * √e * √(Eu Q)) ^ 2 = (5 * 10 ^ 7) ^ 2 * e * Eu Q := by
      rw [mul_pow, mul_pow, Real.sq_sqrt he, Real.sq_sqrt (hE0 Q)]
    refine le_of_eq ?_
    linear_combination 2 * hE
  have hWu : smoothingW b (formP T) C *ᵥ u = (Real.sqrt b : ℂ) • f := by
    have hW := (isUnit_W_and_norm_psi h.walk J h.b0 h.bh h.eta hd).1
    rw [hu, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hW), one_mulVec]
  have hcu := coercive_of h.walk J h.b0 h.bh h.eta hd hf hWu
  have htot := energy_le h.walk h.cs0 h.cs1 (fun p hp => (h.bond p hp).1) J h.b0.le u hcu
  have hsum := (sum_localEnergy_le h J u).trans (mul_le_mul_of_nonneg_left htot (by norm_num))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) he)) (le_of_eq (by ring))

/-- A sum of squares of Hermitian matrices bounded on unit vectors. -/
lemma posSemidef_sub_sum_sq {β : Type*} (t : Finset β) (D : β → Matrix (cube a n) (cube a n) ℂ)
    (hD : ∀ i ∈ t, (D i).IsHermitian) {κ : ℝ}
    (h : ∀ f : cube a n → ℂ, QD.Lib.Smooth.sq f = 1 → ∑ i ∈ t, QD.Lib.Smooth.sq (D i *ᵥ f) ≤ κ) :
    ((κ : ℂ) • (1 : Matrix (cube a n) (cube a n) ℂ) - ∑ i ∈ t, D i * D i).PosSemidef := by
  have hh : (∑ i ∈ t, D i * D i).IsHermitian := by
    refine isSelfAdjoint_sum t fun i hi => ?_
    have e := conjTranspose_mul (D i) (D i)
    rw [(hD i hi).eq] at e
    exact e
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ hh
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have e : star x ⬝ᵥ (((κ : ℂ) • (1 : Matrix (cube a n) (cube a n) ℂ) - ∑ i ∈ t, D i * D i) *ᵥ x) =
      ((κ * QD.Lib.Smooth.sq x - ∑ i ∈ t, QD.Lib.Smooth.sq (D i *ᵥ x) : ℝ) : ℂ) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, star_dot_self_eq, sum_mulVec,
      dotProduct_sum, smul_eq_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : star x ᵥ* D i = star (D i *ᵥ x) := by
      rw [star_mulVec, (hD i hi).eq]
    rw [← mulVec_mulVec, dotProduct_mulVec, h1, star_dot_self_eq]
  rw [e, Complex.zero_le_real, sub_nonneg]
  set s := √(QD.Lib.Smooth.sq x) with hs
  have hsq : QD.Lib.Smooth.sq x = s ^ 2 := (Real.sq_sqrt (sq_nonneg' _)).symm
  rcases (Real.sqrt_nonneg (QD.Lib.Smooth.sq x)).eq_or_lt with h0 | h0
  · have hx : x = 0 := by
      rw [eq_comm, Real.sqrt_eq_zero (sq_nonneg' _)] at h0
      funext i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖x i‖).1 h0 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero] at h2
    subst hx
    simp [QD.Lib.Smooth.sq]
  rw [← hs] at h0
  set f := ((s⁻¹ : ℝ) : ℂ) • x with hf
  have hf1 : QD.Lib.Smooth.sq f = 1 := by
    rw [hf, sq_smul_real, hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0.ne')]
  have h1 := h f hf1
  have h2 : ∀ i, QD.Lib.Smooth.sq (D i *ᵥ f) = (s ^ 2)⁻¹ * QD.Lib.Smooth.sq (D i *ᵥ x) := by
    intro i
    rw [hf, mulVec_smul, sq_smul_real, inv_pow]
  simp only [h2, ← Finset.mul_sum] at h1
  rw [inv_mul_le_iff₀ (pow_pos h0 2)] at h1
  rw [hsq, mul_comm]
  exact h1

/-- **The bound for `∑_Ω (Y - Y^{(Ω)})²`**, proof of Lemma 14.12. -/
lemma posSemidef_of_blocks (h : Frame S L b η cstar) {T C : Matrix (cube a n) (cube a n) ℂ}
    (hd : IsData S J η T C) (hJL : J ^ (8 : ℝ) ≤ L) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (T' C' : Finset (Fin 3 → ℤ) → Matrix (cube a n) (cube a n) ℂ)
    (hd' : ∀ Q ∈ (blocks a n L).parts, IsData S J η (T' Q) (C' Q) ∧ IsRealM (T' Q) ∧ IsRealM (C' Q) ∧
      Loc J δ Q T C (T' Q) (C' Q) ∧ ∀ f' v : cube a n → ℂ, QD.Lib.Smooth.sq f' = 1 →
        ((smoothingW b (formP (T' Q)) (C' Q))ᵀ *ᵥ v = (Real.sqrt b : ℂ) • f' ∨
          smoothingW b (formP (T' Q)) (C' Q) *ᵥ v = (Real.sqrt b : ℂ) • f') →
        localEnergy J b S v (boxAbout (cube a n) (center Q) (6 * L)) ≤ e)
    {κ : ℝ} (hκ : 4 * (2 * (5 * 10 ^ 7) ^ 2 * e * (15 ^ 3 * (16 / cstar)) +
        2 * (blocks a n L).parts.card * (δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b)) ^ 2) ≤ κ)
    {Y : Matrix (cube a n) (cube a n) ℂ} {Y' : Finset (Fin 3 → ℤ) → Matrix (cube a n) (cube a n) ℂ}
    (hY : Y = Complex.I • (smoothingPsi b (smoothingW b (formP T) C) -
      (smoothingPsi b (smoothingW b (formP T) C))ᵀ))
    (hY' : ∀ Q ∈ (blocks a n L).parts, Y' Q = Complex.I • (smoothingPsi b (smoothingW b (formP (T' Q)) (C' Q)) -
      (smoothingPsi b (smoothingW b (formP (T' Q)) (C' Q)))ᵀ))
    (hYh : Y.IsHermitian) (hY'h : ∀ Q ∈ (blocks a n L).parts, (Y' Q).IsHermitian) :
    ((κ : ℂ) • (1 : Matrix (cube a n) (cube a n) ℂ) -
      ∑ Q ∈ (blocks a n L).parts, (Y - Y' Q) * (Y - Y' Q)).PosSemidef := by
  refine posSemidef_sub_sum_sq _ _ (fun Q hQ => hYh.sub (hY'h Q hQ)) fun f hf => le_trans ?_ hκ
  set Ψ := smoothingPsi b (smoothingW b (formP T) C) with hΨ
  set Ψ' := fun Q => smoothingPsi b (smoothingW b (formP (T' Q)) (C' Q)) with hΨ'
  have htr : ∀ T C : Matrix (cube a n) (cube a n) ℂ,
      smoothingPsi b (smoothingW b (formP T) Cᵀ) = (smoothingPsi b (smoothingW b (formP T) C))ᵀ := by
    intro T C
    rw [← smoothingW_transpose, smoothingPsi, smoothingPsi, transpose_smul, transpose_nonsing_inv]
  have h1 := sum_sq_psi_diff_le h hd hJL hδ he T' C' (fun Q hQ => by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hd' Q hQ
    exact ⟨q1, q2, q3, q4, fun f' v hf' hv => q5 f' v hf' (Or.inl hv)⟩) hf
  have h2 := sum_sq_psi_diff_le h (isData_transpose h.walk hd) hJL hδ he T' (fun Q => (C' Q)ᵀ) (fun Q hQ => by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hd' Q hQ
    refine ⟨isData_transpose h.walk q1, q2, q3.transpose, ⟨q4.1, ?_⟩, fun f' v hf' hv => q5 f' v hf' (Or.inr ?_)⟩
    · rw [← transpose_sub]
      exact localized_transpose q4.2
    · rwa [smoothingW_transpose, transpose_transpose] at hv) hf
  simp only [htr] at h2
  have h3 : ∀ Q ∈ (blocks a n L).parts, QD.Lib.Smooth.sq ((Y - Y' Q) *ᵥ f) ≤
      2 * QD.Lib.Smooth.sq ((Ψ' Q - Ψ) *ᵥ f) + 2 * QD.Lib.Smooth.sq (((Ψ' Q)ᵀ - Ψᵀ) *ᵥ f) := by
    intro Q hQ
    have e1 : (Y - Y' Q) *ᵥ f = Complex.I • (((Ψ' Q)ᵀ - Ψᵀ) *ᵥ f - (Ψ' Q - Ψ) *ᵥ f) := by
      have e2 : Y - Y' Q = Complex.I • (((Ψ' Q)ᵀ - Ψᵀ) - (Ψ' Q - Ψ)) := by
        rw [hY, hY' Q hQ, ← smul_sub]
        congr 1
        simp only [hΨ']
        abel
      rw [e2, smul_mulVec, sub_mulVec]
    have e3 : ∀ w : cube a n → ℂ, QD.Lib.Smooth.sq (Complex.I • w) = QD.Lib.Smooth.sq w := fun w => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
    rw [e1, e3]
    have h4 := sqrt_sq_sub_le (((Ψ' Q)ᵀ - Ψᵀ) *ᵥ f) ((Ψ' Q - Ψ) *ᵥ f)
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    rw [Real.sq_sqrt (sq_nonneg' _)] at h5
    refine h5.trans (add_sq_le.trans_eq ?_)
    rw [Real.sq_sqrt (sq_nonneg' _), Real.sq_sqrt (sq_nonneg' _)]
    ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hΨ']
  linarith only [h1, h2]

end QD.M9Smoothing
