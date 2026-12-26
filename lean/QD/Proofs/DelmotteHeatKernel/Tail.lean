module

public import QD.Proofs.DelmotteHeatKernel.Twist
public import QD.Proofs.DelmotteHeatKernel.OnDiagonal

/-!
# Gaussian tails of the columns in a half-space

`tail_le`: with `C_d = (108/c_*)^{3/2}` and `K = 12 C_d e^{200}`, for `s = ±1`, every direction `i`, `n ≥ 1` and `r ≥ 0`,
`∑_{z : s zᵢ ≥ s xᵢ + r} (S^n δ_x)(z)² ≤ K n^{-3/2} e^{-r²/(1200 n)}`.

Strong induction on `n` (Grigor'yan's iteration in discrete time): with `m = ⌈n/2⌉`, `k = ⌊n/2⌋`, split
`S^m δ_x = g + h` at the level `s zᵢ = s xᵢ + 9r/10`; the contraction of `S^k` bounds the part of `g` by the tail at
time `m`, and the Gaffney estimate (`gaffney`) with `δ = r/10` the part of `h` by `e^{-δ²/(24k)} ‖S^m δ_x‖²`.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash

namespace QD.DelmotteHeatKernel

variable {c : Cond}

/-- The mass of `(S^n δ_x)²` in the half-space `{s zᵢ ≥ s xᵢ + r}`. -/
noncomputable def tailSum (c : Cond) (s : ℤ) (i : Fin 3) (x : Site) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ᶠ z, if ((s * x i : ℤ) : ℝ) + r ≤ ((s * z i : ℤ) : ℝ) then col c x n z ^ 2 else 0

lemma tailSum_le_sq (c : Cond) (s : ℤ) (i : Fin 3) (x : Site) (n : ℕ) (r : ℝ) :
    tailSum c s i x n r ≤ ∑ᶠ z, col c x n z ^ 2 :=
  finsum_le_finsum (fs_ite (fs_sq (fs_col c x n)) _) (fs_sq (fs_col c x n)) fun z => by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _

lemma abs_s_le {s : ℤ} (hs : s = 1 ∨ s = -1) : |s| ≤ 1 := by
  rcases hs with h | h <;> simp [h]

/-- Finite speed: the tail vanishes beyond distance `n`. -/
lemma tailSum_eq_zero (c : Cond) {s : ℤ} (hs : s = 1 ∨ s = -1) (i : Fin 3) (x : Site) {n : ℕ} {r : ℝ}
    (hr : (n : ℝ) < r) : tailSum c s i x n r = 0 := by
  have hz : ∀ z : Site, ((s * x i : ℤ) : ℝ) + n < ((s * z i : ℤ) : ℝ) → col c x n z = 0 := by
    refine opPow_eq_zero c (abs_s_le hs) i (fun z hz => ?_) n
    unfold delta
    rw [ite_eq_right_iff]
    intro hzx
    rw [hzx] at hz
    exact absurd hz (lt_irrefl _)
  unfold tailSum
  refine (finsum_congr fun z => ?_).trans finsum_zero
  split_ifs with h
  · rw [hz z (by linarith), sq, zero_mul]
  · rfl

lemma two_rpow_le_three : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  have h : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  nlinarith

lemma rpow_half_le {m n : ℕ} (hn : 1 ≤ n) (hmn : (n : ℝ) ≤ 2 * m) :
    (m : ℝ) ^ (-(3 / 2) : ℝ) ≤ 3 * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    calc (m : ℝ) ^ (-(3 / 2) : ℝ) ≤ ((n : ℝ) / 2) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hnR.le (by norm_num), Real.inv_rpow (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
      _ ≤ 3 * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right two_rpow_le_three (by positivity)

/-- **Gaussian tail in a half-space.** -/
theorem tail_le {cstar : ℝ} (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (i : Fin 3) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : Site, ∀ r : ℝ, 0 ≤ r →
      tailSum c s i x n r ≤ 12 * (108 / cstar) ^ (3 / 2 : ℝ) * Real.exp 200 * (n : ℝ) ^ (-(3 / 2) : ℝ) *
        Real.exp (-(r ^ 2 / (1200 * n))) := by
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  set Cd : ℝ := (108 / cstar) ^ (3 / 2 : ℝ) with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x r hr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : 0 ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  have hdiag := sq_col_le hcs hc hdeg x hn
  by_cases hsmall : r ^ 2 / (1200 * n) < 200
  · -- small deviations: the on-diagonal bound
    refine (tailSum_le_sq c s i x n r).trans (hdiag.trans ?_)
    have h1 : Real.exp (-200) ≤ Real.exp (-(r ^ 2 / (1200 * n))) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 200 * Real.exp (-200) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Cd ≤ 12 * Cd * Real.exp 200 * Real.exp (-200) := by
      rw [mul_assoc, h2]
      linarith
    calc Cd * (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ 12 * Cd * Real.exp 200 * Real.exp (-200) * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hnp
      _ ≤ 12 * Cd * Real.exp 200 * Real.exp (-(r ^ 2 / (1200 * n))) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
          gcongr
      _ = _ := by ring
  push Not at hsmall
  by_cases hfar : (n : ℝ) < r
  · rw [tailSum_eq_zero c hs i x hfar]
    positivity
  push Not at hfar
  -- the main step: `n ≥ 2`
  have hn2 : 2 ≤ n := by
    by_contra h
    push Not at h
    have h1 : n = 1 := by omega
    subst h1
    rw [Nat.cast_one] at hfar
    have : r ^ 2 ≤ 1 := by nlinarith
    rw [Nat.cast_one, mul_one, le_div_iff₀ (by norm_num)] at hsmall
    linarith
  set k := n / 2 with hk
  set m := n - k with hm
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hnkm : n = k + m := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk2 : (k : ℝ) * 2 ≤ n := by
    have : k * 2 ≤ n := Nat.div_mul_le_self n 2
    exact_mod_cast this
  have hk4 : (n : ℝ) ≤ 4 * k := by
    have : n ≤ 4 * k := by omega
    exact_mod_cast this
  have hm2 : (n : ℝ) ≤ 2 * m := by
    have : n ≤ 2 * m := by omega
    exact_mod_cast this
  have hm34 : 4 * (m : ℝ) ≤ 3 * n := by
    have : 4 * m ≤ 3 * n := by omega
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  -- the split
  set u := col c x m with hu
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((s * x i : ℤ) : ℝ) + 9 / 10 * r := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site → ℝ, g = fun z => if a ≤ ((s * z i : ℤ) : ℝ) then u z else 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Site → ℝ, h = fun z => if a ≤ ((s * z i : ℤ) : ℝ) then 0 else u z := ⟨_, rfl⟩
  have hufs : u.HasFiniteSupport := fs_col c x m
  have hgfs : g.HasFiniteSupport := by rw [hg]; exact fs_ite hufs _
  have hhfs : h.HasFiniteSupport := hufs.subset fun z hz => by
    rw [mem_support] at hz ⊢
    intro hu0
    apply hz
    rw [hh]
    dsimp only
    split_ifs <;> simp [hu0]
  have hgh : u = g + h := by
    funext z
    rw [hg, hh, Pi.add_apply]
    split_ifs <;> simp
  have hcoln : col c x n = opPow c k g + opPow c k h := by
    rw [← opPow_add, ← hgh, hu]
    unfold col
    rw [hnkm, opPow_add_iter]
  have hPg := fs_opPow c k hgfs
  have hPh := fs_opPow c k hhfs
  -- the pointwise split of the tail
  set P : Site → Prop := fun z => ((s * x i : ℤ) : ℝ) + r ≤ ((s * z i : ℤ) : ℝ)
  have hpt : ∀ z, (if P z then col c x n z ^ 2 else 0) ≤
      2 * opPow c k g z ^ 2 + 2 * (if a + r / 10 ≤ ((s * z i : ℤ) : ℝ) then opPow c k h z ^ 2 else 0) := by
    intro z
    have hPz : P z ↔ a + r / 10 ≤ ((s * z i : ℤ) : ℝ) := by
      simp only [P, ha]
      constructor <;> intro h' <;> linarith
    rw [hcoln, Pi.add_apply]
    by_cases hz : P z
    · rw [ite_eq_left hz, ite_eq_left (hPz.mp hz)]
      nlinarith [sq_nonneg (opPow c k g z - opPow c k h z)]
    · rw [ite_eq_right hz]
      positivity
  have hT : tailSum c s i x n r ≤ 2 * ∑ᶠ z, opPow c k g z ^ 2 +
      2 * ∑ᶠ z, (if a + r / 10 ≤ ((s * z i : ℤ) : ℝ) then opPow c k h z ^ 2 else 0) := by
    unfold tailSum
    have hfs1 := fs_cmul (fs_sq hPg) 2
    have hfs2 := fs_cmul (fs_ite (fs_sq hPh) (fun z => a + r / 10 ≤ ((s * z i : ℤ) : ℝ))) 2
    calc _ ≤ ∑ᶠ z, (2 * opPow c k g z ^ 2 +
          2 * (if a + r / 10 ≤ ((s * z i : ℤ) : ℝ) then opPow c k h z ^ 2 else 0)) :=
          finsum_le_finsum (fs_ite (fs_sq (fs_col c x n)) _) (fs_add hfs1 hfs2) hpt
      _ = _ := by rw [finsum_add_distrib hfs1 hfs2, ← mul_finsum, ← mul_finsum]
  -- the far part through the tail at time `m`
  have hG : ∑ᶠ z, opPow c k g z ^ 2 ≤ tailSum c s i x m (9 / 10 * r) := by
    refine (sq_opPow_le hc0 hdeg k hgfs).trans (le_of_eq ?_)
    unfold tailSum
    rw [← ha]
    refine finsum_congr fun z => ?_
    rw [hg]
    dsimp only
    split_ifs <;> simp [hu]
  -- the near part through the Gaffney estimate
  have hH : ∑ᶠ z, (if a + r / 10 ≤ ((s * z i : ℤ) : ℝ) then opPow c k h z ^ 2 else 0) ≤
      Real.exp (-((r / 10) ^ 2 / (24 * k))) * ∑ᶠ z, u z ^ 2 := by
    have hh0 : ∀ z : Site, a < ((s * z i : ℤ) : ℝ) → h z = 0 := by
      intro z hz
      rw [hh]
      dsimp only
      rw [ite_eq_left hz.le]
    refine (gaffney hc0 hdeg hs i hhfs hh0 hk1 (by positivity) (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left (finsum_le_finsum (fs_sq hhfs) (fs_sq hufs) fun z => ?_) (by positivity)
    rw [hh]
    dsimp only
    split_ifs
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
    · exact le_rfl
  -- the bounds at time `m`
  have hIH := ih m hmn hm1 x (9 / 10 * r) (by positivity)
  have hdiagm := sq_col_le hcs hc hdeg x hm1
  have hpow := rpow_half_le hn hm2
  set E : ℝ := Real.exp (-(r ^ 2 / (1200 * n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- exponent at time `m`
  have hexpm : Real.exp (-((9 / 10 * r) ^ 2 / (1200 * m))) ≤ E * Real.exp (-16) := by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : r ^ 2 / (1200 * n) * (27 / 25) ≤ (9 / 10 * r) ^ 2 / (1200 * m) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg r]
    nlinarith
  have hexp16 : Real.exp (-16) ≤ 1 / 12 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 16]
  -- exponent of the Gaffney term
  have hexpk : Real.exp (-((r / 10) ^ 2 / (24 * k))) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r]
  set K : ℝ := 12 * Cd * Real.exp 200 with hK
  have hKCd : 12 * Cd ≤ K := by
    rw [hK]
    have : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
    nlinarith
  have hK0 : 0 ≤ K := by positivity
  have hKK : K / 2 + 6 * Cd ≤ K := by linarith
  have hmp : 0 ≤ (m : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  clear_value K E Cd
  calc tailSum c s i x n r
      ≤ 2 * tailSum c s i x m (9 / 10 * r) + 2 * (Real.exp (-((r / 10) ^ 2 / (24 * k))) * ∑ᶠ z, u z ^ 2) := by
        linarith
    _ ≤ 2 * (K * (m : ℝ) ^ (-(3 / 2) : ℝ) * (E * Real.exp (-16))) +
          2 * (E * (Cd * (m : ℝ) ^ (-(3 / 2) : ℝ))) := by
        have h1 : tailSum c s i x m (9 / 10 * r) ≤ K * (m : ℝ) ^ (-(3 / 2) : ℝ) * (E * Real.exp (-16)) :=
          hIH.trans (mul_le_mul_of_nonneg_left hexpm (mul_nonneg hK0 hmp))
        have h2 : Real.exp (-((r / 10) ^ 2 / (24 * k))) * ∑ᶠ z, u z ^ 2 ≤ E * (Cd * (m : ℝ) ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul hexpk (by rw [hu, hCd]; exact hdiagm) (finsum_nonneg fun _ => sq_nonneg _) hE0.le
        linarith
    _ ≤ 2 * (K * (3 * (n : ℝ) ^ (-(3 / 2) : ℝ)) * (E * (1 / 12))) +
          2 * (E * (Cd * (3 * (n : ℝ) ^ (-(3 / 2) : ℝ)))) := by
        have h1 : K * (m : ℝ) ^ (-(3 / 2) : ℝ) * (E * Real.exp (-16)) ≤
            K * (3 * (n : ℝ) ^ (-(3 / 2) : ℝ)) * (E * (1 / 12)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hK0) (mul_le_mul_of_nonneg_left hexp16 hE0.le)
            (mul_nonneg hE0.le (Real.exp_pos _).le) (mul_nonneg hK0 (mul_nonneg (by norm_num) hnp))
        have h2 : E * (Cd * (m : ℝ) ^ (-(3 / 2) : ℝ)) ≤ E * (Cd * (3 * (n : ℝ) ^ (-(3 / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCd0) hE0.le
        linarith
    _ = (K / 2 + 6 * Cd) * ((n : ℝ) ^ (-(3 / 2) : ℝ) * E) := by ring
    _ ≤ K * ((n : ℝ) ^ (-(3 / 2) : ℝ) * E) :=
        mul_le_mul_of_nonneg_right hKK (mul_nonneg hnp hE0.le)
    _ = K * (n : ℝ) ^ (-(3 / 2) : ℝ) * E := by ring

end QD.DelmotteHeatKernel
