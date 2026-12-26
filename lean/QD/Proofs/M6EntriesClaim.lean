module

public import QD.Statements.M6.M6Group
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6EntriesClaim
public import QD.Lib.Profile
public import QD.Lib.SupDist
public import QD.Proofs.M6EntriesClaim.Sum

/-!
# Proof of `M6EntriesClaim` ((10.20), (10.21)): summing the group estimates (§10.3)
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6EntriesClaim

open QD.Lib.RootSites

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.M6Group.Stmt → QD.M6Profiles.Stmt → QD.M6EntriesClaim.Stmt := by
  intro hG hP a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨Cpr₀, hCpr₀, h1⟩ := hG a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := le_trans hCpr₀ hCpr
  have hCpr0 : 0 < Cpr := by linarith
  have hq40 : (40 : ℝ) ≤ q := le_trans (by norm_num) hq
  obtain ⟨Cg, hCg, M₀, h2⟩ := h1 Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨C, hC, h3⟩ := hP Cpr hCpr1
  obtain ⟨Cp, hCp, h4, -⟩ := h3 q hq40
  set K₁ : ℝ := Cg * (4 * Cp + 1) with hK₁
  set K₂ : ℝ := 4 * Cp * Cg with hK₂
  set Cq : ℝ := 4 * C * Cg ^ 2 + 4 * C * Cg + K₁ + K₂ + K₁ * C + K₂ * C with hCq
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have t1 : 0 ≤ 4 * C * Cg ^ 2 := by positivity
  have t2 : 0 ≤ 4 * C * Cg := by positivity
  have t3 : 0 ≤ K₁ * C := by positivity
  have t4 : 0 ≤ K₂ * C := by positivity
  have c1 : 4 * C * Cg ^ 2 ≤ Cq := by linarith
  have c2 : 4 * C * Cg ≤ Cq := by linarith
  have c3 : K₁ ≤ Cq := by linarith
  have c4 : K₂ ≤ Cq := by linarith
  have c5 : K₁ * C ≤ Cq := by linarith
  have c6 : K₂ * C ≤ Cq := by linarith
  have hCq0 : 0 < Cq := by linarith
  refine ⟨Cq, hCq0, max M₀ 1, fun M hM n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1 hs2 hheight
    H' hH' hR g => ?_⟩
  intro S z m hbranch hstop G τ h f G₂ hG₂
  have hgr := h2 M (le_trans (le_max_left _ _) hM) n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1 hs2 hheight
    H' hH' hR g hbranch hstop G₂ hG₂
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM))
  -- the length
  have hτ : 0 ≤ τ := sub_nonneg.mpr hs1
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  have hsum0 : 0 < τ + η := by
    rcases hη0.lt_or_eq with h0 | h0
    · linarith
    · have := hs2 h0.symm
      change 0 < 1 - s + η
      linarith
  have hh0 : 0 < h := Real.rpow_pos_of_pos hsum0 _
  have hhlow : 1 / √2 ≤ h := by
    have h5 : τ + η ≤ 2 := by
      change 1 - s + η ≤ 2
      linarith
    change 1 / √2 ≤ (τ + η) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hsum0.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hsum0) (Real.sqrt_le_sqrt h5)
  have ht0 : 0 < √h := Real.sqrt_pos.mpr hh0
  have hh32 : h ^ (3 / 2 : ℝ) = h * √h := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh0, Real.rpow_one]
  have hh52 : h ^ (5 / 2 : ℝ) = h ^ 2 * √h := by
    rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hh0, Real.rpow_two]
  -- the profiles
  let p : Λ → Λ → ℝ := fun x y => profile Cpr q h x.1 y.1
  have hp0 : ∀ u v : Λ, 0 ≤ p u v := fun u v => by
    have : 0 ≤ (supDist u.1 v.1 : ℝ) / (Cpr * q * h) := by
      have : 0 < q := by linarith
      positivity
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hpf : ∀ u v : Λ, p u v ^ 2 = f u v := fun u v => (sq _).trans (QD.Lib.Profile.profile_mul_self hCpr0 hq40 hh0 _ _)
  have hf0 : ∀ u v : Λ, 0 ≤ f u v := fun u v => (hpf u v) ▸ sq_nonneg _
  have hfsym : ∀ u v : Λ, f u v = f v u := fun u v => by
    change M6.sqProfile Cpr q h u.1 v.1 = M6.sqProfile Cpr q h v.1 u.1
    unfold M6.sqProfile
    rw [Lib.SupDist.supDist_comm]
  have hpsym : ∀ u v : Λ, p u v = p v u := fun u v => by
    change profile Cpr q h u.1 v.1 = profile Cpr q h v.1 u.1
    unfold profile
    rw [Lib.SupDist.supDist_comm]
  have hfrow : ∀ x : Λ, ∑ y, f x y ≤ C * h ^ 2 := fun x => by
    rw [Finset.sum_coe_sort Λ fun v => M6.sqProfile Cpr q h x.1 v]
    exact ((h4 Λ h hhlow).1 x.1).1
  have hfsq : ∀ x : Λ, ∑ y, f x y ^ 2 ≤ C * h := fun x => by
    rw [Finset.sum_coe_sort Λ fun v => M6.sqProfile Cpr q h x.1 v ^ 2]
    exact ((h4 Λ h hhlow).1 x.1).2.1
  have hff : ∀ x y : Λ, ∑ u, f x u * f u y ≤ Cp * (h ^ 2 * f x y) := fun x y => by
    rw [Finset.sum_coe_sort Λ fun v => M6.sqProfile Cpr q h x.1 v * M6.sqProfile Cpr q h v y.1]
    exact ((h4 Λ h hhlow).2.1 x.1 y.1).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCp.le)
  have hppc : ∀ x y : Λ, ∑ u, p x u * p u y ≤ Cp * (h ^ (5 / 2 : ℝ) * p x y) := fun x y => by
    rw [Finset.sum_coe_sort Λ fun v => profile Cpr q h x.1 v * profile Cpr q h v y.1]
    exact ((h4 Λ h hhlow).2.1 x.1 y.1).2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCp.le)
  -- the groups
  let dirs : Root Λ → Finset (CubeDirection Λ M) := fun bA => Finset.univ.filter (fun ι => ι.root = bA)
  have hfib : ∀ F : CubeDirection Λ M → ℝ, ∑ ι, F ι = ∑ bA : Root Λ, ∑ ι ∈ dirs bA, F ι := fun F =>
    (Finset.sum_fiberwise _ _ _).symm
  have hsqrt : ∀ (s' : Finset (CubeDirection Λ M)) (F : CubeDirection Λ M → ℂ) (B : ℝ),
      √(∑ ι ∈ s', ‖F ι‖ ^ 2) ≤ B → ∑ ι ∈ s', ‖F ι‖ ^ 2 ≤ B ^ 2 := fun s' F B hB =>
    (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans hB)).mp hB
  -- (10.20), the trace field
  have hxi : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff S s G (direction S ι) x‖ ^ 2 ≤
      Cq * h / (M : ℝ) ^ 2 := by
    intro x
    have h5 : ∀ bA : Root Λ, ∑ ι ∈ dirs bA, ‖traceCoeff S s G (direction S ι) x‖ ^ 2 ≤
        (Cg * (M : ℝ)⁻¹) ^ 2 * f x bA.site ^ 2 := by
      intro bA
      rw [← mul_pow]
      refine hsqrt _ _ _ ?_
      exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM0.le (Real.sqrt_nonneg h)) (norm_nonneg _))).trans
        (hgr bA x x).1
    rw [hfib]
    refine (Finset.sum_le_sum fun bA _ => h5 bA).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((sum_root_site_le (fun u => f x u ^ 2) fun u => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left (hfsq x) (by norm_num))) (sq_nonneg _)).trans ?_
    have e1 : (Cg * (M : ℝ)⁻¹) ^ 2 * (4 * (C * h)) = (4 * C * Cg ^ 2) * h / (M : ℝ) ^ 2 := by ring
    rw [e1]
    gcongr
  have hb : ∀ x : Λ, ∑ bA : Root Λ, ‖rootTraceDrift S s G bA x‖ ≤ Cq * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 := by
    intro x
    have h5 : ∀ bA : Root Λ, ‖rootTraceDrift S s G bA x‖ ≤ Cg / ((M : ℝ) ^ 2 * √h) * f x bA.site := by
      intro bA
      have h6 : (M : ℝ) * √h * ‖rootTraceDrift S s G bA x‖ ≤ Cg * (M : ℝ)⁻¹ * f x bA.site :=
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hgr bA x x).1
      have h7 := (le_div_iff₀' (mul_pos hM0 ht0)).mpr h6
      refine h7.trans_eq ?_
      field_simp
    refine (Finset.sum_le_sum fun bA _ => h5 bA).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((sum_root_site_le (fun u => f x u) (hf0 x)).trans
      (mul_le_mul_of_nonneg_left (hfrow x) (by norm_num))) (by positivity)).trans ?_
    have e1 : Cg / ((M : ℝ) ^ 2 * √h) * (4 * (C * h ^ 2)) = (4 * C * Cg) * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 := by
      have e2 : h ^ 2 = h ^ (3 / 2 : ℝ) * √h := by rw [hh32, mul_assoc, Real.mul_self_sqrt hh0.le, sq]
      rw [e2]
      field_simp
    rw [e1]
    gcongr
  -- the two-resolvent matrix
  have hN : ∀ x y : Λ, √(∑ ι : CubeDirection Λ M, ‖pairNoise S s G G₂ ι x y‖ ^ 2) ≤ K₁ * h * f x y / M := by
    intro x y
    have h5 : ∀ bA : Root Λ, ∑ ι ∈ dirs bA, ‖pairNoise S s G G₂ ι x y‖ ^ 2 ≤
        (Cg * (M : ℝ)⁻¹ * p x y) ^ 2 * (f x bA.site * f bA.site y) := by
      intro bA
      have h6 : √(∑ ι ∈ dirs bA, ‖pairNoise S s G G₂ ι x y‖ ^ 2) ≤
          Cg * (M : ℝ)⁻¹ * p x bA.site * p y bA.site * p x y :=
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM0.le (Real.sqrt_nonneg h)) (norm_nonneg _))).trans
          (hgr bA x y).2.1
      refine (hsqrt _ _ _ h6).trans_eq ?_
      rw [hfsym bA.site y, ← hpf x bA.site, ← hpf y bA.site]
      ring
    have h7 : ∑ ι : CubeDirection Λ M, ‖pairNoise S s G G₂ ι x y‖ ^ 2 ≤ (K₁ * h * f x y / M) ^ 2 := by
      rw [hfib]
      refine (Finset.sum_le_sum fun bA _ => h5 bA).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((sum_root_site_le (fun u => f x u * f u y)
        fun u => mul_nonneg (hf0 _ _) (hf0 _ _)).trans (mul_le_mul_of_nonneg_left (hff x y) (by norm_num)))
        (sq_nonneg _)).trans ?_
      have h8 : 4 * Cp ≤ (4 * Cp + 1) ^ 2 := by nlinarith only [sq_nonneg (4 * Cp - 1), hCp]
      have e1 : (Cg * (M : ℝ)⁻¹ * p x y) ^ 2 * (4 * (Cp * (h ^ 2 * f x y))) =
          (4 * Cp) * (Cg * h * f x y / M) ^ 2 := by
        rw [mul_pow, hpf]
        ring
      have e2 : (K₁ * h * f x y / M) ^ 2 = (4 * Cp + 1) ^ 2 * (Cg * h * f x y / M) ^ 2 := by
        rw [hK₁]
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    have hf := hf0 x y
    exact (Real.sqrt_le_left (by positivity)).mpr h7
  have hPsi : ∀ x y : Λ, ∑ bA : Root Λ, ‖pairRootDrift S s G G₂ bA x y‖ ≤ K₂ * h ^ 2 * f x y / (M : ℝ) ^ 2 := by
    intro x y
    have h5 : ∀ bA : Root Λ, ‖pairRootDrift S s G G₂ bA x y‖ ≤
        Cg * p x y / ((M : ℝ) ^ 2 * √h) * (p x bA.site * p bA.site y) := by
      intro bA
      have h6 : (M : ℝ) * √h * ‖pairRootDrift S s G G₂ bA x y‖ ≤
          Cg * (M : ℝ)⁻¹ * p x bA.site * p y bA.site * p x y :=
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hgr bA x y).2.1
      have h7 := (le_div_iff₀' (mul_pos hM0 ht0)).mpr h6
      refine h7.trans_eq ?_
      rw [hpsym bA.site y]
      field_simp
    refine (Finset.sum_le_sum fun bA _ => h5 bA).trans ?_
    rw [← Finset.mul_sum]
    have hp := hp0 x y
    refine (mul_le_mul_of_nonneg_left ((sum_root_site_le (fun u => p x u * p u y)
      fun u => mul_nonneg (hp0 _ _) (hp0 _ _)).trans (mul_le_mul_of_nonneg_left (hppc x y) (by norm_num)))
      (by positivity)).trans_eq ?_
    rw [hK₂, ← hpf x y, hh52]
    field_simp
  refine ⟨fun x y => ⟨hxi x, hb x, (hN x y).trans ?_, (hPsi x y).trans ?_⟩, fun ℬ => ⟨?_, ?_⟩⟩
  · have := hf0 x y
    gcongr
  · have := hf0 x y
    gcongr
  · set e : Λ → Λ → ℝ := fun x y => K₁ * h * f x y / M with he
    have he0 : ∀ x y, 0 ≤ e x y := fun x y => by
      have := hf0 x y
      positivity
    have herow : ∀ x, ∑ y, e x y ≤ K₁ * C * h ^ 3 / M := fun x => by
      have e1 : ∑ y, e x y = K₁ * h / M * ∑ y, f x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by simp only [he]; ring
      have e2 : K₁ * C * h ^ 3 / M = K₁ * h / M * (C * h ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (hfrow x) (by positivity)
    have hecol : ∀ y, ∑ x, e x y ≤ K₁ * C * h ^ 3 / M := fun y => by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (herow y)
      simp only [he, hfsym x y]
    have h5 : familyVariance (fun ι : CubeDirection Λ M => if ι.root ∈ ℬ then pairNoise S s G G₂ ι else 0) ≤
        (K₁ * C * h ^ 3 / M) ^ 2 := by
      refine familyVariance_le_of_entry _ e he0 (fun x y => ?_) _ (by positivity) herow hecol
      refine le_trans (Finset.sum_le_sum fun ι _ => ?_) ((Real.sqrt_le_left (he0 x y)).mp (hN x y))
      split_ifs
      · exact le_rfl
      · rw [Matrix.zero_apply, norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
    refine ((Real.sqrt_le_left (by positivity)).mpr h5).trans ?_
    gcongr
  · have hent : ∀ x y : Λ, ‖(∑ bA ∈ ℬ, pairRootDrift S s G G₂ bA) x y‖ ≤ K₂ * h ^ 2 / (M : ℝ) ^ 2 * f x y := by
      intro x y
      rw [Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ℬ) fun _ _ _ => norm_nonneg _).trans ?_
      exact (hPsi x y).trans_eq (by ring)
    have hrow : ∀ x, ∑ y, K₂ * h ^ 2 / (M : ℝ) ^ 2 * f x y ≤ K₂ * C * h ^ 4 / (M : ℝ) ^ 2 := fun x => by
      rw [← Finset.mul_sum]
      have e2 : K₂ * C * h ^ 4 / (M : ℝ) ^ 2 = K₂ * h ^ 2 / (M : ℝ) ^ 2 * (C * h ^ 2) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (hfrow x) (by positivity)
    have h5 : ‖∑ bA ∈ ℬ, pairRootDrift S s G G₂ bA‖ ≤ K₂ * C * h ^ 4 / (M : ℝ) ^ 2 := by
      refine QD.Lib.Schur.norm_le_of_row_col_sum _ (by positivity)
        (fun x => (Finset.sum_le_sum fun y _ => hent x y).trans (hrow x)) (fun y => ?_)
      refine (Finset.sum_le_sum fun x _ => hent x y).trans ?_
      simp only [hfsym _ y]
      exact hrow y
    refine le_trans h5 ?_
    gcongr

end QD.M6EntriesClaim
