module

public import QD.Statements.M6.M6MonotoneClaim
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Monotonicity of the profiles and one-step comparison (`M6MonotoneClaim`, §10.2)
-/

public section

namespace QD.M6MonotoneClaim

/-- `(1 + a/q)^q` increases with `q` for `a ≥ 0`. -/
private lemma base_mono {a q q' : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hqq : q ≤ q') :
    (1 + a / q) ^ q ≤ (1 + a / q') ^ q' := by
  have hq' : 0 < q' := hq.trans_le hqq
  have h1 : 0 ≤ a / q' := div_nonneg ha hq'.le
  have hb : 1 + a / q ≤ (1 + a / q') ^ (q' / q) := by
    have := one_add_mul_self_le_rpow_one_add (s := a / q') (by linarith) (p := q' / q)
      ((one_le_div hq).2 hqq)
    have he : q' / q * (a / q') = a / q := by field_simp
    rwa [he] at this
  calc (1 + a / q) ^ q ≤ ((1 + a / q') ^ (q' / q)) ^ q :=
        Real.rpow_le_rpow (add_nonneg zero_le_one (div_nonneg ha hq.le)) hb hq.le
    _ = (1 + a / q') ^ q' := by
        rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hq.ne']

private lemma base_pos {Cpr q h d : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (hd : 0 ≤ d) :
    0 < 1 + d / (Cpr * q * h) := by
  have : 0 ≤ d / (Cpr * q * h) := div_nonneg hd (by positivity)
  linarith

private lemma profile_eq_sqrt {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h)
    (x y : Fin 3 → ℤ) : profile Cpr q h x y = √(M6.sqProfile Cpr q h x y) := by
  have hb := base_pos hC hq hh (Nat.cast_nonneg (α := ℝ) (supDist x y))
  have h1 : (0 : ℝ) ≤ 1 + (supDist x y : ℝ) := by positivity
  unfold profile M6.sqProfile
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (inv_nonneg.2 h1) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_neg_one, ← Real.rpow_mul h1, ← Real.rpow_mul hb.le]
  congr 2 <;> ring

private lemma sqProfile_order {Cpr q q' h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hqq : q ≤ q')
    (hh : 0 < h) (x y : Fin 3 → ℤ) : M6.sqProfile Cpr q' h x y ≤ M6.sqProfile Cpr q h x y := by
  have hq' : 0 < q' := hq.trans_le hqq
  have hd := Nat.cast_nonneg (α := ℝ) (supDist x y)
  have hb := base_pos hC hq hh hd
  have hb' := base_pos hC hq' hh hd
  unfold M6.sqProfile
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_neg hb.le, Real.rpow_neg hb'.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hb _) ?_
  have e : ∀ r : ℝ, (supDist x y : ℝ) / (Cpr * r * h) = (supDist x y : ℝ) / (Cpr * h) / r := by
    intro r
    rw [div_div]
    ring_nf
  rw [e q, e q']
  exact base_mono (div_nonneg hd (by positivity)) hq hqq

private lemma sqProfile_length {Cpr q h h' : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h)
    (hhh : h ≤ h') (x y : Fin 3 → ℤ) : M6.sqProfile Cpr q h x y ≤ M6.sqProfile Cpr q h' x y := by
  have hh' : 0 < h' := hh.trans_le hhh
  have hd := Nat.cast_nonneg (α := ℝ) (supDist x y)
  have hb' := base_pos hC hq hh' hd
  unfold M6.sqProfile
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow_of_nonpos hb' ?_ (by linarith)
  gcongr

private lemma sqProfile_step {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 1 / √2 ≤ h)
    {x y x' y' : Fin 3 → ℤ} (h1 : supDist x' y' ≤ supDist x y + 1)
    (h2 : supDist x y ≤ supDist x' y' + 1) :
    M6.sqProfile Cpr q h x y ≤ 2 * Real.exp (√2 / Cpr) * M6.sqProfile Cpr q h x' y' := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  unfold M6.sqProfile
  have h1' : (supDist x' y' : ℝ) ≤ supDist x y + 1 := by exact_mod_cast h1
  have h2' : (supDist x y : ℝ) ≤ supDist x' y' + 1 := by exact_mod_cast h2
  have hd := Nat.cast_nonneg (α := ℝ) (supDist x y)
  have hd' := Nat.cast_nonneg (α := ℝ) (supDist x' y')
  generalize (supDist x y : ℝ) = d at *
  generalize (supDist x' y' : ℝ) = d' at *
  have hb := base_pos hC hq hh0 hd
  have hb' := base_pos hC hq hh0 hd'
  have hA : (1 + d)⁻¹ ≤ 2 * (1 + d')⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hk : 0 < Cpr * q * h := by positivity
  have hstep : 1 + d' / (Cpr * q * h) ≤ (1 + d / (Cpr * q * h)) * (1 + 1 / (Cpr * q * h)) := by
    have e1 : d' / (Cpr * q * h) ≤ d / (Cpr * q * h) + 1 / (Cpr * q * h) := by
      rw [← add_div]
      gcongr
    have e2 : 0 ≤ d / (Cpr * q * h) * (1 / (Cpr * q * h)) :=
      mul_nonneg (div_nonneg hd hk.le) (by positivity)
    nlinarith only [e1, e2]
  have hexp : (1 + 1 / (Cpr * q * h)) ^ q ≤ Real.exp (√2 / Cpr) := by
    have h0 : 0 ≤ 1 / (Cpr * q * h) := by positivity
    have hsh : 1 ≤ √2 * h := by
      have := (div_le_iff₀ hs).1 hh
      linarith
    calc (1 + 1 / (Cpr * q * h)) ^ q ≤ (Real.exp (1 / (Cpr * q * h))) ^ q :=
          Real.rpow_le_rpow (by linarith)
            (by linarith [Real.add_one_le_exp (1 / (Cpr * q * h))]) hq.le
      _ = Real.exp (1 / (Cpr * q * h) * q) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (√2 / Cpr) := by
          refine Real.exp_le_exp.2 ?_
          have e : 1 / (Cpr * q * h) * q = 1 / h / Cpr := by field_simp
          rw [e]
          gcongr
          exact (div_le_iff₀ hh0).2 hsh
  have hB : (1 + d / (Cpr * q * h)) ^ (-q)
      ≤ Real.exp (√2 / Cpr) * (1 + d' / (Cpr * q * h)) ^ (-q) := by
    rw [Real.rpow_neg hb.le, Real.rpow_neg hb'.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hb' _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb _)]
    calc (1 + d' / (Cpr * q * h)) ^ q
        ≤ ((1 + d / (Cpr * q * h)) * (1 + 1 / (Cpr * q * h))) ^ q :=
          Real.rpow_le_rpow hb'.le hstep hq.le
      _ = (1 + d / (Cpr * q * h)) ^ q * (1 + 1 / (Cpr * q * h)) ^ q :=
          Real.mul_rpow hb.le (add_nonneg zero_le_one (by positivity))
      _ ≤ (1 + d / (Cpr * q * h)) ^ q * Real.exp (√2 / Cpr) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hb.le _)
  calc (1 + d)⁻¹ * (1 + d / (Cpr * q * h)) ^ (-q)
      ≤ (2 * (1 + d')⁻¹) * (Real.exp (√2 / Cpr) * (1 + d' / (Cpr * q * h)) ^ (-q)) :=
        mul_le_mul hA hB (Real.rpow_nonneg hb.le _) (by positivity)
    _ = _ := by ring

private lemma profile_step {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h)
    {x y x' y' : Fin 3 → ℤ}
    (hf : M6.sqProfile Cpr q h x y ≤ 2 * Real.exp (√2 / Cpr) * M6.sqProfile Cpr q h x' y') :
    profile Cpr q h x y ≤ 2 * Real.exp (√2 / Cpr) * profile Cpr q h x' y' := by
  have hK : 1 ≤ 2 * Real.exp (√2 / Cpr) := by
    have := Real.one_le_exp (x := √2 / Cpr) (by positivity)
    linarith
  rw [profile_eq_sqrt hC hq hh, profile_eq_sqrt hC hq hh]
  refine (Real.sqrt_le_sqrt hf).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hK]⟩

theorem proof : Stmt := by
  intro Cpr hCpr
  have hC : 0 < Cpr := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro q q' h hq hqq hh x y
    have hq0 : 0 < q := by linarith
    have hf := sqProfile_order hC hq0 hqq hh x y
    refine ⟨hf, ?_⟩
    rw [profile_eq_sqrt hC (hq0.trans_le hqq) hh, profile_eq_sqrt hC hq0 hh]
    exact Real.sqrt_le_sqrt hf
  · intro q h hq hh x x' y hxx
    have hq0 : 0 < q := by linarith
    have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
    have hxx' : supDist x' x ≤ 1 := Lib.SupDist.supDist_comm x x' ▸ hxx
    have a1 : supDist x' y ≤ supDist x y + 1 := by
      have := Lib.Walk.supDist_triangle x' x y
      omega
    have a2 : supDist x y ≤ supDist x' y + 1 := by
      have := Lib.Walk.supDist_triangle x x' y
      omega
    have s1 := sqProfile_step hC hq0 hh a1 a2
    have s2 : M6.sqProfile Cpr q h y x ≤ 2 * Real.exp (√2 / Cpr) * M6.sqProfile Cpr q h y x' :=
      sqProfile_step hC hq0 hh (by rw [Lib.SupDist.supDist_comm y x', Lib.SupDist.supDist_comm y x]; exact a1)
        (by rw [Lib.SupDist.supDist_comm y x', Lib.SupDist.supDist_comm y x]; exact a2)
    exact ⟨s1, s2, profile_step hC hq0 hh0 s1, profile_step hC hq0 hh0 s2⟩
  · intro q h h' hq hh hhh x y
    have hq0 : 0 < q := by linarith
    have hf := sqProfile_length hC hq0 hh hhh x y
    refine ⟨hf, ?_⟩
    rw [profile_eq_sqrt hC hq0 hh, profile_eq_sqrt hC hq0 (hh.trans_le hhh)]
    exact Real.sqrt_le_sqrt hf

end QD.M6MonotoneClaim
