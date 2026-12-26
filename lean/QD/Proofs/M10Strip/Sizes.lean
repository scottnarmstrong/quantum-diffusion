module

public import QD.Defs.Setting.Lengths
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import QD.Proofs.M10Strip.Path
public import QD.Lib.LengthLarge
public import QD.Lib.MomentKernel
public import QD.Lib.MscLipschitz

/-!
# Lemma 15.5: the sizes

The cube about `x` and the distance of the box `𝒜_J(x)` from its complement, the size of the
cut bound (15.1) on that cube, the conditions "for large `M`" on the length `J`, the blocks from the cut bound, and the union of
the exceptional events.
-/

public section

open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace QD.M10Strip

variable {M : ℕ}

/-- **The cube centred near `x`** (proof of Lemma 15.5): a site within `R` of `x` lies in the cube of side `n` about `x` and is at
distance at least `n/3` from its complement, once `n ≥ 6 (R + 1)`. -/
lemma cube_about (x x' : Site) {n : ℕ} {R : ℝ} (hn : 6 * (R + 1) ≤ n) (hx' : (supDist x' x : ℝ) ≤ R) :
    x' ∈ cube (fun i => x i - (n / 2 : ℕ)) n ∧
      ∀ y : Site, y ∉ cube (fun i => x i - (n / 2 : ℕ)) n → (n : ℝ) / 3 ≤ supDist x' y := by
  have hR : 0 ≤ R := (Nat.cast_nonneg _).trans hx'
  set d : ℕ := supDist x' x with hd
  have hdn : 6 * d + 6 ≤ n := by
    have : 6 * (d : ℝ) + 6 ≤ n := by linarith only [hn, hx']
    exact_mod_cast this
  have habs : ∀ i, -(d : ℤ) ≤ x' i - x i ∧ x' i - x i ≤ d := by
    intro i
    have h1 : (x' i - x i).natAbs ≤ d := by
      rw [hd]
      exact Finset.le_sup (f := fun i => (x' i - x i).natAbs) (Finset.mem_univ i)
    omega
  have hmem : ∀ y : Site, y ∈ cube (fun i => x i - (n / 2 : ℕ)) n ↔
      ∀ i, x i - (n / 2 : ℕ) + 1 ≤ y i ∧ y i ≤ x i - (n / 2 : ℕ) + n := by
    intro y
    simp only [cube, box, Finset.mem_Icc, Pi.le_def]
    exact forall_and.symm
  refine ⟨(hmem x').2 fun i => ?_, fun y hy => ?_⟩
  · have := habs i
    omega
  · rw [hmem] at hy
    obtain ⟨i, hi⟩ := not_forall.1 hy
    have h1 : (x' i - y i).natAbs ≤ supDist x' y :=
      Finset.le_sup (f := fun i => (x' i - y i).natAbs) (Finset.mem_univ i)
    have h2 : n ≤ 3 * supDist x' y := by
      have := habs i
      omega
    have h3 : (n : ℝ) ≤ 3 * (supDist x' y : ℝ) := by exact_mod_cast h2
    linarith only [h3]

/-- **The cut bound on the cube of side about `J^{100B}`** (proof of Lemma 15.5) is at most
`J^{-30}`. -/
lemma cut_small {Cc cc CD J B η : ℝ} {n : ℕ} (hCc : 0 < Cc) (hcc : 0 < cc) (hM : 0 < M) (hJ : 2 ≤ J) (hB : 1 ≤ B)
    (hn1 : J ^ (100 * B) ≤ n) (hn2 : (n : ℝ) ≤ 2 * J ^ (100 * B)) (hη : J ^ (-(12 * B)) ≤ η)
    (hCD : 2 * |CD| ≤ J) (hC : 16 * Cc ≤ J) (hc : 3 / cc ≤ J) (hlog : Real.log n ≤ J)
    (hexp : (424 * B + 33) * Real.log J ≤ J) :
    Cc * (n : ℝ) ^ 4 * cutBound CD n M * η ^ (-2 : ℤ) * Real.exp (-(cc * ((n : ℝ) / 3) * η / cutBound CD n M)) ≤
      J ^ (-30 : ℝ) := by
  have hJ0 : 0 < J := two_pos.trans_le hJ
  have hJ1 : 1 ≤ J := one_le_two.trans hJ
  have hη0 : 0 < η := (Real.rpow_pos_of_pos hJ0 _).trans_le hη
  have hη2 : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη0.le _
  rcases le_or_gt (cutBound CD n M) 0 with hb | hb
  · refine le_trans ?_ (Real.rpow_nonneg hJ0.le _)
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ hη2) (Real.exp_pos _).le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCc.le (pow_nonneg (Nat.cast_nonneg _) _)) hb
  have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hJ0 _).trans_le hn1
  have hn1' : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by linarith)).trans hn1
  have hbJ : cutBound CD n M ≤ J ^ 2 := by
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
    have hsq : √(Real.log n / M) ≤ 1 + J := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have h1 : Real.log n / M ≤ J := (div_le_self hlog0 (by exact_mod_cast hM)).trans hlog
      nlinarith only [h1, hJ0]
    unfold cutBound at hb ⊢
    have h2 : 0 ≤ 1 + √(Real.log n / M) := add_nonneg zero_le_one (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_right (le_abs_self CD) h2).trans ?_
    have h3 : |CD| ≤ J / 2 := by linarith only [hCD]
    have h4 : 1 + √(Real.log n / M) ≤ 2 * J := by linarith only [hsq, hJ]
    refine (mul_le_mul h3 h4 h2 (by linarith)).trans_eq ?_
    ring
  have hn4 : (n : ℝ) ^ 4 ≤ 16 * J ^ (400 * B) := by
    refine (pow_le_pow_left₀ hn0.le hn2 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hJ0.le, show (2 : ℝ) ^ 4 = 16 by norm_num,
      show 100 * B * ((4 : ℕ) : ℝ) = 400 * B by push_cast; ring]
  have hηi : η ^ (-2 : ℤ) ≤ J ^ (24 * B) := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    refine (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hJ0 _) 2)
      (pow_le_pow_left₀ (Real.rpow_nonneg hJ0.le _) hη 2)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hJ0.le, ← Real.rpow_neg hJ0.le]
    congr 1
    push_cast
    ring
  have hsmall : J ≤ cc * ((n : ℝ) / 3) * η / cutBound CD n M := by
    rw [le_div_iff₀ hb]
    refine (mul_le_mul_of_nonneg_left hbJ hJ0.le).trans ?_
    have h1 : J ^ (88 * B) ≤ (n : ℝ) * η := by
      have e : J ^ (88 * B) = J ^ (100 * B) * J ^ (-(12 * B)) := by
        rw [← Real.rpow_add hJ0]
        ring_nf
      rw [e]
      exact mul_le_mul hn1 hη (Real.rpow_nonneg hJ0.le _) hn0.le
    have h2 : J ^ (4 : ℝ) ≤ J ^ (88 * B) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have h3 : (3 : ℝ) ≤ cc * J := by
      have := (div_le_iff₀ hcc).1 hc
      linarith only [this]
    have h4 : J ^ (4 : ℝ) = J ^ 4 := by exact_mod_cast Real.rpow_natCast J 4
    have h5 : cc * J ^ 4 ≤ cc * ((n : ℝ) * η) := mul_le_mul_of_nonneg_left (h4 ▸ h2.trans h1) hcc.le
    have h6 : 3 * J ^ 3 ≤ cc * J * J ^ 3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hJ0.le _)
    have e1 : J * J ^ 2 = J ^ 3 := by ring
    have e2 : cc * J * J ^ 3 = cc * J ^ 4 := by ring
    have e3 : cc * ((n : ℝ) / 3) * η = cc * ((n : ℝ) * η) / 3 := by ring
    rw [e1, e3, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm]
    exact h6.trans (e2 ▸ h5)
  have hex : Real.exp (-(cc * ((n : ℝ) / 3) * η / cutBound CD n M)) ≤ J ^ (-(424 * B + 33)) := by
    rw [Real.rpow_def_of_pos hJ0, Real.exp_le_exp]
    linarith only [hsmall, hexp]
  have h1 : Cc * (n : ℝ) ^ 4 ≤ J * J ^ (400 * B) := by
    refine (mul_le_mul_of_nonneg_left hn4 hCc.le).trans ?_
    rw [← mul_assoc, mul_comm Cc]
    exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hJ0.le _)
  have h2 : Cc * (n : ℝ) ^ 4 * cutBound CD n M ≤ J * J ^ (400 * B) * J ^ 2 :=
    mul_le_mul h1 hbJ hb.le (mul_nonneg hJ0.le (Real.rpow_nonneg hJ0.le _))
  have h3 : Cc * (n : ℝ) ^ 4 * cutBound CD n M * η ^ (-2 : ℤ) ≤ J * J ^ (400 * B) * J ^ 2 * J ^ (24 * B) :=
    mul_le_mul h2 hηi hη2 (mul_nonneg (mul_nonneg hJ0.le (Real.rpow_nonneg hJ0.le _)) (pow_nonneg hJ0.le _))
  refine (mul_le_mul h3 hex (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg hJ0.le
    (Real.rpow_nonneg hJ0.le _)) (pow_nonneg hJ0.le _)) (Real.rpow_nonneg hJ0.le _))).trans_eq ?_
  have e : J * J ^ (400 * B) * J ^ 2 * J ^ (24 * B) = J ^ (424 * B + 3) := by
    have e3 : J * J ^ 2 = J ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [show 424 * B + 3 = 3 + 400 * B + 24 * B by ring, Real.rpow_add hJ0, Real.rpow_add hJ0, ← e3]
    ring
  rw [e, ← Real.rpow_add hJ0]
  ring_nf

/-- **The blocks from the cut bound** (proof of Lemma 15.5): from (15.1) for the columns and the
adjoints. -/
lemma cutNear_of {Λ : Finset Site} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Cc cc bn m E η R δ : ℝ} (x' : Λ) (hR : ∀ y : Site, y ∉ Λ → R ≤ supDist x'.1 y)
    (hη : 0 < η) (hη1 : η ≤ 1) (hR0 : 0 ≤ R) (hδ : 0 ≤ δ)
    (hsmall : Cc * m * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) ≤ δ)
    (hcut : ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
        let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
        let bound : ℝ := Cc * m * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖
        ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 *ᵥ restrictToCube Λ ψ)‖ ≤ bound ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - z)⁻¹)) ψ -
            extendCubeVec (G1ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ bound) :
    CutNear Φ H E η δ x' := by
  set A := Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) with hA
  have hsupp : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x'.1) →
      ‖A ψ - extendCubeVec (finRes H E η *ᵥ restrictToCube Λ ψ)‖ ≤ δ * ‖ψ‖ ∧
      ‖ContinuousLinearMap.adjoint A ψ - extendCubeVec ((finRes H E η)ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ δ * ‖ψ‖ := by
    intro ψ hψ
    have h := hcut E η R hη hη1 hR0 ψ fun p hp => by
      rw [hψ p hp]
      exact ⟨x'.2, hR⟩
    have hb := mul_le_mul_of_nonneg_right hsmall (norm_nonneg ψ)
    exact ⟨h.1.trans hb, h.2.trans hb⟩
  have h1 := cut_block A (finRes H E η) x'.2 hδ fun ψ hψ => (hsupp ψ hψ).1
  have h2 := cut_block (ContinuousLinearMap.adjoint A) (finRes H E η)ᴴ x'.2 hδ fun ψ hψ => (hsupp ψ hψ).2
  have hblk : ∀ u v : Λ, block (finRes H E η)ᴴ u v = (block (finRes H E η) v u)ᴴ := fun _ _ => rfl
  intro y
  have e1 : latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x'.1 = siteBlock M A y x'.1 := rfl
  have e2 : latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x'.1 y = siteBlock M A x'.1 y := rfl
  have hstar : ∀ K : Matrix (Fin M) (Fin M) ℂ, ‖siteBlock M (ContinuousLinearMap.adjoint A) y x'.1 - Kᴴ‖ =
      ‖siteBlock M A x'.1 y - K‖ := by
    intro K
    rw [siteBlock_adjoint, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  have h1y := h1 y
  have h2y := h2 y
  rw [e1, e2]
  constructor
  · intro hy
    rw [dite_eq_left hy] at h1y h2y
    rw [hblk, hstar] at h2y
    exact ⟨h1y, h2y⟩
  · intro hy
    rw [dite_eq_right hy, sub_zero] at h1y h2y
    rw [siteBlock_adjoint, Matrix.l2_opNorm_conjTranspose] at h2y
    exact ⟨h1y, h2y⟩

/-- The boundary value `msc(E + i0)` is Lipschitz on the bulk interval. -/
lemma msc_lipschitz {a b : ℝ} (ha : -2 < a) (hb : b < 2) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ E ∈ Set.Icc a b, ∀ E' ∈ Set.Icc a b, ‖mscBoundary E' - mscBoundary E‖ ≤ L * |E - E'| := by
  set A : ℝ := max |a| |b| with hA
  refine ⟨(2 * √((4 - A ^ 2) / 64))⁻¹, inv_nonneg.2 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)),
    fun E hE E' hE' => ?_⟩
  have hab : a ≤ b := hE.1.trans hE.2
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have h := QD.Lib.MscLipschitz.norm_mval_sub_le (E := E') (η := 0) (E' := E) (η' := 0)
    (abs_le_max_abs_abs hE'.1 hE'.2) (abs_le_max_abs_abs hE.1 hE.2) hA2 le_rfl zero_le_one le_rfl zero_le_one
  rw [QD.Lib.Moment.mval_eq, QD.Lib.Moment.mval_eq, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)] at h
  refine h.trans_eq ?_
  have e : (⟨E', 0⟩ : ℂ) - ⟨E, 0⟩ = ((E' - E : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, div_eq_inv_mul]

/-- The union of the exceptions: two events and one event for each of the mesh energies. -/
lemma prob_cover {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {bad A₁ A₂ : Set Ω} {N : ℕ} (T : Fin N → Set Ω)
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hsub : ∀ ω, ω ∉ A₁ → ω ∉ A₂ → (∀ i, ω ∉ T i) → ω ∉ bad)
    (h1 : P A₁ ≤ ENNReal.ofReal p) (h2 : P A₂ ≤ ENNReal.ofReal q) (hT : ∀ i, P (T i) ≤ ENNReal.ofReal r) :
    P bad ≤ ENNReal.ofReal (p + q + N * r) := by
  have hcov : bad ⊆ A₁ ∪ A₂ ∪ ⋃ i, T i := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
    exact hsub ω hno.1.1 hno.1.2 hno.2 hω
  have hsum : P (⋃ i, T i) ≤ ENNReal.ofReal (N * r) := by
    refine (measure_iUnion_fintype_le P T).trans ((Finset.sum_le_sum fun i _ => hT i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_add (add_nonneg hp hq) (mul_nonneg (Nat.cast_nonneg _) hr), ENNReal.ofReal_add hp hq]
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) hsum))

end QD.M10Strip
