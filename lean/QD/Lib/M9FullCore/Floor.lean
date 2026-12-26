module

public import QD.Lib.SmoothBoxes
public import QD.Lib.PhiEnergy
public import QD.Lib.EnergyForm
public import QD.Lib.RefInverse
public import QD.Lib.Walk
public import QD.Defs.M9.Replacement
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M1.M1Variational

/-!
# Lemma 14.20: the energy floor for functions supported in a box (Step 3, (14.37))

proof of Lemma 14.20 ("For `f` in the statement use (6.25) with `r = J` on a fixed enlargement with a positive
fraction outside the support. Since `f` vanishes there, `‖f‖² ≤ CJ^{0.1} fᵗ𝒰f` by (5.45)"). For real `f` supported in a
box of radius `ρ ≥ J` about a site and a real transform `T` with `‖T - 1‖ ≤ 1/2`, on a cube of side at least `8ρ`:
`‖f‖² ≤ K (ρ/J)² fᵗ𝒰f`, `𝒰 = formU S J^{-2} T` (`sum_sq_le_formU`). The enlargement is the box of radius `8ρ` about a site of the
support (`QD.boxAbout`); the support fills at most a quarter of it, so `‖f‖² ≤ 3 ∑ (f - mean)²` on it (`sum_sq_le_of_half_zero`).
The energy floor of `ℰ_τ` at `r = J` needed by (6.25) is `QD.Lib.PhiEnergy.isEnergyFloor_phi`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **A function vanishing on half of a set** is bounded by its deviation from the mean there. -/
lemma sum_sq_le_of_half_zero (Q : Finset (Fin 3 → ℤ)) (hQ : Q ⊆ Λ) (f : Λ → ℝ)
    (hz : 2 * ((Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0).card : ℝ) ≤ Q.card) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x ^ 2 ≤
      3 * ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), (f x - boxMean Q f) ^ 2 := by
  set s := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hs
  have hcard : s.card = Q.card := by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x _ y _ hxy => Subtype.ext hxy) fun y hy => ⟨⟨y, hQ hy⟩, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
  set N : ℝ := (Q.card : ℝ) with hN
  set a := boxMean Q f with ha
  have hsum : ∑ x ∈ s, f x = N * a := by
    by_cases h0 : N = 0
    · have hs0 : s = ∅ := by
        rw [← Finset.card_eq_zero, hcard]
        rw [hN] at h0
        exact_mod_cast h0
      rw [hs0, Finset.sum_empty, h0, zero_mul]
    · rw [ha, boxMean, ← hs, ← hN, mul_div_cancel₀ _ h0]
  have hdev : ∑ x ∈ s, (f x - a) ^ 2 = ∑ x ∈ s, f x ^ 2 - N * a ^ 2 := by
    have e : ∀ x ∈ s, (f x - a) ^ 2 = f x ^ 2 - 2 * a * f x + a ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, hcard, nsmul_eq_mul, ← hN]
    ring
  set z := s.filter (fun x => f x = 0) with hzdef
  have hnz : s.filter (fun x => ¬ f x = 0) = Finset.univ.filter (fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0) := by
    rw [hs, Finset.filter_filter]
  have hzc : N ≤ 2 * (z.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => f x = 0)
    rw [hnz, hcard] at h
    have h' : (z.card : ℝ) + (Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0).card = N := by
      rw [hN, ← h]
      push_cast
      ring
    linarith
  have hzsum : (z.card : ℝ) * a ^ 2 ≤ ∑ x ∈ s, (f x - a) ^ 2 := by
    have e : ∑ x ∈ z, (f x - a) ^ 2 = z.card * a ^ 2 := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2, zero_sub, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

lemma star_ofReal_vec (f : Λ → ℝ) : star (fun x => (f x : ℂ)) = fun x => (f x : ℂ) := by
  funext x
  simp [Complex.conj_ofReal]

lemma natCast_toNat_eq {t : ℤ} (h : 0 ≤ t) : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

/-- The box of radius `R` about a site of the cube has sides at most `3R`. -/
lemma isBoxWithSidesAtMost_boxAbout {a : Fin 3 → ℤ} {n : ℕ} (hΛ : Λ = cube a n) (x : Λ) {R : ℝ} (hR : 1 ≤ R) :
    IsBoxWithSidesAtMost (3 * R) (boxAbout Λ x.1 R) := by
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  refine ⟨_, _, fun i => ?_, QD.Lib.Smooth.boxAbout_eq_box hΛ x.1 (by linarith), fun i => ?_⟩
  · have := QD.Lib.Smooth.mem_cube_iff.1 hx i
    simp only [max_le_iff, le_min_iff]
    omega
  · have hb := (QD.Lib.Smooth.side_bounds hx hR i).1
    have h0 : 0 ≤ min (a i + n) (x.1 i + ⌊R⌋₊) + 1 - max (a i + 1) (x.1 i - ⌊R⌋₊) := by
      have := QD.Lib.Smooth.mem_cube_iff.1 hx i
      omega
    rw [natCast_toNat_eq h0] at hb
    rw [boxSide]
    push_cast at hb ⊢
    linarith

/-- **`‖f‖² ≤ K (ρ/J)² fᵗ𝒰f`** for real `f` supported in a box of radius `ρ` (proof of Lemma 14.20). -/
theorem sum_sq_le_formU (hBoxes : QD.M2Boxes.Stmt) (hVar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) : ∃ K : ℝ, 0 < K ∧
    ∀ (a : Fin 3 → ℤ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), Λ = cube a n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ J ρ : ℝ, 1 ≤ J → J ≤ ρ → 8 * ρ ≤ n →
    ∀ T : Matrix Λ Λ ℂ, (∀ x y, (T x y).im = 0) → matOpNorm (T - 1) ≤ 1 / 2 →
    ∀ f : Λ → ℝ, IsSupportedInBox ρ f →
      ∑ x, f x ^ 2 ≤ K * (ρ / J) ^ 2 *
        ((fun x => (f x : ℂ)) ⬝ᵥ (formU (walkMatrix c Λ) (tauOf J) T *ᵥ fun x => (f x : ℂ))).re := by
  obtain ⟨C, hC, hB⟩ := hBoxes cstar (1 / 2) hc0 hc1 (by norm_num)
  refine ⟨6912 * C, by positivity, ?_⟩
  intro a n Λ hΛ c hc hdeg J ρ hJ hJρ hρn T hTre hT f hf
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hJ0 : 0 < J := by linarith
  have hρ1 : 1 ≤ ρ := hJ.trans hJρ
  set v : Λ → ℂ := fun x => (f x : ℂ) with hv
  set S := walkMatrix c Λ with hS
  set U := formU S (tauOf J) T with hU
  set ℰ := energyForm S (tauOf J) 0 with hℰ
  have hfloor : IsEnergyFloor S ℰ J (1 / 2) := by
    have hW := QD.Lib.Smooth.isWalk_walkMatrix (Λ := Λ) c (fun x j => hc0.le.trans (hc x j)) hdeg
    obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ)
      (fun x j => hc0.le.trans (hc x j)) hdeg
    rw [hℰ, QD.Lib.Smooth.energyForm_eq_phi hW (by linarith)]
    exact QD.Lib.PhiEnergy.isEnergyFloor_phi hW hL (by linarith)
  -- `𝒰 ⪰ (1 - d)² ℰ` and `𝒰 ⪰ 0` ((5.45))
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hbox : IsBox Λ := ⟨fun i => a i + 1, fun i => a i + n, fun i => by simp only; omega, by rw [hΛ, cube]⟩
  have hTu : IsUnit T := by
    refine QD.Lib.RefInverse.isUnit_of_near (B := 1) (Bi := 1) (b := 1) (e := 1 / 2) (Matrix.one_mul 1)
      QD.Lib.Approx.norm_one_le ?_ (by norm_num)
    rw [norm_sub_rev]
    exact hT
  obtain ⟨-, hUeq, -, hUpsd, -, -, -, hcomp⟩ := (hVar cstar hc0 hc1 Λ hbox c hc hdeg (tauOf J) hτ).2 T hTre hTu
  have hd1 : matOpNorm (T - 1) ≤ 1 := by linarith
  have hpsd := (hcomp hd1).dotProduct_mulVec_nonneg v
  have hpsdU := hUpsd.dotProduct_mulVec_nonneg v
  have hUU : U = refU S (tauOf J) T := by rw [hU, hUeq]
  rw [star_ofReal_vec] at hpsd hpsdU
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] at hpsd
  have hre := (Complex.le_def.1 hpsd).1
  have hreU := (Complex.le_def.1 hpsdU).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre hreU
  set uU := (v ⬝ᵥ (refU S (tauOf J) T *ᵥ v)).re with huU
  set uE := (v ⬝ᵥ (ℰ *ᵥ v)).re with huE
  have hd0 : 0 ≤ matOpNorm (T - 1) := norm_nonneg _
  have hEU : uE ≤ 4 * uU := by
    have h14 : 1 / 4 ≤ (1 - matOpNorm (T - 1)) ^ 2 := by nlinarith
    rcases le_total 0 uE with h | h
    · nlinarith
    · linarith
  -- the support and the enlargement
  by_cases hsupp : ∃ x₀ : Λ, f x₀ ≠ 0
  swap
  · push Not at hsupp
    have : ∑ x, f x ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by rw [hsupp x]; ring
    rw [this, hUU, ← huU]
    have : 0 ≤ (ρ / J) ^ 2 := sq_nonneg _
    exact mul_nonneg (by positivity) hreU
  obtain ⟨x₀, hx₀⟩ := hsupp
  obtain ⟨c₀, hc₀⟩ := hf
  have hnear : ∀ x : Λ, f x ≠ 0 → (supDist x₀.1 x.1 : ℝ) ≤ 2 * ρ := by
    intro x hx
    have h1 : (supDist x₀.1 x.1 : ℝ) ≤ supDist x₀.1 c₀ + supDist c₀ x.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle x₀.1 c₀ x.1
    rw [QD.Lib.SupDist.supDist_comm x₀.1 c₀] at h1
    linarith [hc₀ x hx, hc₀ x₀ hx₀]
  set Q := boxAbout Λ x₀.1 (8 * ρ) with hQ
  have hQΛ : Q ⊆ Λ := QD.Lib.Smooth.boxAbout_subset _ _
  have hinQ : ∀ x : Λ, f x ≠ 0 → x.1 ∈ Q := fun x hx =>
    Finset.mem_filter.2 ⟨x.2, (hnear x hx).trans (by linarith)⟩
  have hz : 2 * ((Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0).card : ℝ) ≤ Q.card := by
    have h1 : ((Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0).card : ℝ) ≤ (boxAbout Λ x₀.1 (2 * ρ)).card := by
      have : (Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ f x ≠ 0).card ≤ (boxAbout Λ x₀.1 (2 * ρ)).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_filter.2 ⟨x.2, hnear x (Finset.mem_filter.1 hx).2.2⟩
      exact_mod_cast this
    have h2 := QD.Lib.Smooth.card_boxAbout_le hΛ x₀ (by linarith : (1 : ℝ) ≤ 2 * ρ)
    have h3 := QD.Lib.Smooth.card_boxAbout_ge hΛ x₀ (by linarith : (1 : ℝ) ≤ 8 * ρ) hρn
    have h4 : 2 * (3 * (2 * ρ)) ^ 3 ≤ (8 * ρ) ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < ρ) 3]
    linarith
  have h3 := sum_sq_le_of_half_zero Q hQΛ f hz
  have hall : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x ^ 2 = ∑ x, f x ^ 2 :=
    Finset.sum_filter_of_ne fun x _ hx => hinQ x fun h0 => hx (by rw [h0]; ring)
  -- (6.25) on the single box `Q`
  have hP := (hB n Λ ⟨a, hΛ⟩ c hc hdeg ℰ J hJ0 hfloor (24 * ρ) (by linarith) 1 Unit (fun _ => Q)
    (fun _ => ⟨by simpa [show (3 : ℝ) * (8 * ρ) = 24 * ρ by ring] using
      isBoxWithSidesAtMost_boxAbout hΛ x₀ (by linarith : (1 : ℝ) ≤ 8 * ρ), hQΛ⟩)
    (fun x => by simpa using Finset.card_le_univ (Finset.univ.filter fun _ : Unit => x ∈ Q))).1 f
  rw [Fintype.sum_unique, star_ofReal_vec] at hP
  have e24 : C * ((1 : ℕ) : ℝ) * (24 * ρ / J) ^ 2 = 576 * C * (ρ / J) ^ 2 := by
    push_cast
    ring
  rw [e24] at hP
  rw [← hall, hUU, ← huU]
  rw [← hv, ← huE] at hP
  have hk : 0 ≤ 576 * C * (ρ / J) ^ 2 := by positivity
  have hP' : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), (f x - boxMean Q f) ^ 2 ≤
      576 * C * (ρ / J) ^ 2 * uE := hP
  have h5 : 576 * C * (ρ / J) ^ 2 * uE ≤ 576 * C * (ρ / J) ^ 2 * (4 * uU) := mul_le_mul_of_nonneg_left hEU hk
  nlinarith

end QD.Lib.M9FullCore
