module

public import QD.Proofs.Shells.Identity

/-!
# Proposition 19.3: outward paths

Source: (Step 2): the restriction of `A^k v` to the outer shell sees the shell of radius `l - k` only
through `k` outward steps, each with least singular value at least `K⁻¹`; hence `max_k ‖P A^{-(k+1)}ψ‖ ≥ c_l K^{-(l+1)²}`.
-/

public section

open Complex
open scoped Matrix

namespace QD.Shells

open QD.Lib.ExtendCube QD.Lib.L1Shells

lemma vecNorm2_comp_le {α β : Type*} [Fintype α] [Fintype β] {e : α → β} (he : Function.Injective e) (x : β → ℂ) :
    vecNorm2 (x ∘ e) ≤ vecNorm2 x := by
  classical
  refine Real.sqrt_le_sqrt ?_
  have h : ∑ a, ‖x (e a)‖ ^ 2 = ∑ b ∈ Finset.univ.image e, ‖x b‖ ^ 2 :=
    (Finset.sum_image (f := fun b => ‖x b‖ ^ 2) fun _ _ _ _ k => he k).symm
  exact h.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

lemma vecNorm2_comp_eq {α β : Type*} [Fintype α] [Fintype β] {e : α → β} (he : Function.Injective e) {x : β → ℂ}
    (h0 : ∀ b ∉ Set.range e, x b = 0) : vecNorm2 (x ∘ e) = vecNorm2 x := by
  refine congrArg Real.sqrt (Fintype.sum_of_injective e he _ (fun b => ‖x b‖ ^ 2) (fun b hb => ?_) fun _ => rfl)
  rw [h0 b hb, norm_zero, zero_pow two_ne_zero]

variable {M : ℕ} {H : Mat M} {x₀ : Site} {l : ℕ} {E K : ℝ}

/-- The part of a vector on `𝖢` on the sphere of radius `n`. -/
@[expose] def shellMask (x₀ : Site) (l n : ℕ) (v : shellBall x₀ l × Fin M → ℂ) : shellBall x₀ l × Fin M → ℂ :=
  fun a => if Site.norm1 (a.1.1 - x₀) = n then v a else 0

/-- The inclusion of the orbitals of the sphere of radius `n ≤ l` into those of `𝖢`. -/
@[expose] def shellIncl (x₀ : Site) {n l : ℕ} (hn : n ≤ l) (q : shellSet x₀ n × Fin M) : shellBall x₀ l × Fin M :=
  (⟨q.1.1, mem_shellBall.2 ((mem_shellSet.1 q.1.2).trans_le (by exact_mod_cast hn))⟩, q.2)

lemma shellIncl_injective {n : ℕ} (hn : n ≤ l) : Function.Injective (shellIncl (M := M) x₀ hn) := by
  intro p q h
  have h1 := congrArg (fun a : shellBall x₀ l × Fin M => a.1.1) h
  exact Prod.ext (Subtype.ext h1) (congrArg (fun a : shellBall x₀ l × Fin M => a.2) h)

lemma mem_range_shellIncl {n : ℕ} (hn : n ≤ l) {a : shellBall x₀ l × Fin M} (ha : Site.norm1 (a.1.1 - x₀) = n) :
    a ∈ Set.range (shellIncl (M := M) x₀ hn) :=
  ⟨(⟨a.1.1, mem_shellSet.2 ha⟩, a.2), rfl⟩

lemma vecNorm2_shellMask {n : ℕ} (hn : n ≤ l) (v : shellBall x₀ l × Fin M → ℂ) :
    vecNorm2 (shellMask x₀ l n v) = vecNorm2 (v ∘ shellIncl x₀ hn) := by
  have h : shellMask x₀ l n v ∘ shellIncl x₀ hn = v ∘ shellIncl x₀ hn := by
    funext q
    exact ite_eq_left (mem_shellSet.1 q.1.2)
  rw [← h, vecNorm2_comp_eq (shellIncl_injective hn)]
  intro a ha
  exact ite_eq_right fun k => ha (mem_range_shellIncl hn k)

lemma ballMatrix_apply_of_ne (z : ℂ) {a b : shellBall x₀ l × Fin M} (h : a ≠ b) :
    ballMatrix H x₀ l z a b = H (a.1.1, a.2) (b.1.1, b.2) := by
  simp [ballMatrix, matCompress, h]

lemma ballMatrix_far (hH : IsShellSetting H) (z : ℂ) {a b : shellBall x₀ l × Fin M}
    (h : Site.norm1 (b.1.1 - x₀) + 1 < Site.norm1 (a.1.1 - x₀)) : ballMatrix H x₀ l z a b = 0 := by
  have hab : a ≠ b := fun k => by
    rw [k] at h
    omega
  rw [ballMatrix_apply_of_ne z hab]
  exact entry_eq_zero_of_farther hH.2.1 x₀ (a := (a.1.1, a.2)) (b := (b.1.1, b.2)) h

/-- A vector supported in the radius `n` is mapped to one supported in the radius `n + k` by `A^k`. -/
lemma pow_supp (hH : IsShellSetting H) (z : ℂ) {v : shellBall x₀ l × Fin M → ℂ} {n : ℕ}
    (hv : ∀ a, (n : ℤ) < Site.norm1 (a.1.1 - x₀) → v a = 0) (k : ℕ) (a : shellBall x₀ l × Fin M)
    (ha : ((n + k : ℕ) : ℤ) < Site.norm1 (a.1.1 - x₀)) : (ballMatrix H x₀ l z ^ k *ᵥ v) a = 0 := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    exact hv a ha
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine Finset.sum_eq_zero fun b _ => ?_
    change ballMatrix H x₀ l z a b * (ballMatrix H x₀ l z ^ k *ᵥ v) b = 0
    by_cases hb : ((n + k : ℕ) : ℤ) < Site.norm1 (b.1.1 - x₀)
    · rw [ih b hb, mul_zero]
    · rw [ballMatrix_far hH z (by push_cast at ha hb ⊢; omega), zero_mul]

/-- One outward step: the shell bound (i). -/
lemma outward_step (z : ℂ) {n : ℕ} (hn : n + 1 ≤ l)
    (hlow : ∀ u : shellSet x₀ n × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress H (shellSet x₀ (n + 1)) (shellSet x₀ n) *ᵥ u))
    (v : shellBall x₀ l × Fin M → ℂ) :
    K⁻¹ * vecNorm2 (shellMask x₀ l n v) ≤
      vecNorm2 (shellMask x₀ l (n + 1) (ballMatrix H x₀ l z *ᵥ shellMask x₀ l n v)) := by
  have hn' : n ≤ l := by omega
  have e : matCompress H (shellSet x₀ (n + 1)) (shellSet x₀ n) *ᵥ (v ∘ shellIncl x₀ hn') =
      (ballMatrix H x₀ l z *ᵥ shellMask x₀ l n v) ∘ shellIncl x₀ hn := by
    funext p
    refine Fintype.sum_of_injective (shellIncl x₀ hn') (shellIncl_injective hn') _
      (fun b => ballMatrix H x₀ l z (shellIncl x₀ hn p) b * shellMask x₀ l n v b) (fun b hb => ?_) fun q => ?_
    · rw [shellMask, ite_eq_right fun k => hb (mem_range_shellIncl hn' k), mul_zero]
    · have hne : shellIncl x₀ hn p ≠ shellIncl x₀ hn' q := by
        intro k
        have h1 := congrArg (fun a : shellBall x₀ l × Fin M => Site.norm1 (a.1.1 - x₀)) k
        have h2 := mem_shellSet.1 p.1.2
        have h3 := mem_shellSet.1 q.1.2
        change Site.norm1 (p.1.1 - x₀) = Site.norm1 (q.1.1 - x₀) at h1
        omega
      rw [ballMatrix_apply_of_ne z hne, shellMask, ite_eq_left (show Site.norm1 ((shellIncl x₀ hn' q).1.1 - x₀) = n from
        mem_shellSet.1 q.1.2)]
      rfl
  rw [vecNorm2_shellMask hn', vecNorm2_shellMask hn]
  exact e ▸ hlow _

/-- `k` outward steps from the sphere of radius `i`. -/
lemma outward_pow (hH : IsShellSetting H) (hK : 0 ≤ K) (z : ℂ)
    (hlow : ∀ n : ℕ, n < l → ∀ u : shellSet x₀ n × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress H (shellSet x₀ (n + 1)) (shellSet x₀ n) *ᵥ u))
    (v : shellBall x₀ l × Fin M → ℂ) (i k : ℕ) (hik : i + k ≤ l) :
    K⁻¹ ^ k * vecNorm2 (shellMask x₀ l i v) ≤
      vecNorm2 (shellMask x₀ l (i + k) (ballMatrix H x₀ l z ^ k *ᵥ shellMask x₀ l i v)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, pow_zero, Matrix.one_mulVec, add_zero]
    have h : shellMask x₀ l i (shellMask x₀ l i v) = shellMask x₀ l i v := by
      funext a
      simp only [shellMask]
      split_ifs <;> rfl
    rw [h]
  | succ k ih =>
    set y := ballMatrix H x₀ l z ^ k *ᵥ shellMask x₀ l i v with hy
    have hsupp : ∀ a : shellBall x₀ l × Fin M, ((i + k : ℕ) : ℤ) < Site.norm1 (a.1.1 - x₀) → y a = 0 :=
      pow_supp hH z (fun a ha => ite_eq_right (by omega)) k
    have e : shellMask x₀ l (i + (k + 1)) (ballMatrix H x₀ l z *ᵥ y) =
        shellMask x₀ l (i + k + 1) (ballMatrix H x₀ l z *ᵥ shellMask x₀ l (i + k) y) := by
      funext a
      change (if _ then _ else _) = if _ then _ else _
      refine ite_congr rfl (fun ha => Finset.sum_congr rfl fun b _ => ?_) fun _ => rfl
      change ballMatrix H x₀ l z a b * y b = ballMatrix H x₀ l z a b * shellMask x₀ l (i + k) y b
      rcases lt_trichotomy (Site.norm1 (b.1.1 - x₀)) ((i + k : ℕ) : ℤ) with hb | hb | hb
      · rw [ballMatrix_far hH z (by push_cast at ha hb; omega), zero_mul, zero_mul]
      · rw [shellMask, ite_eq_left hb]
      · rw [hsupp b hb, shellMask, ite_eq_right (ne_of_gt hb)]
    rw [pow_succ' (ballMatrix H x₀ l z), ← Matrix.mulVec_mulVec, ← hy, e, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (inv_nonneg.2 hK)).trans ?_
    exact outward_step z (by omega) (hlow _ (by omega)) y

lemma vecNorm2_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {C : ℝ} (hA : matOpNorm A ≤ C)
    (k : ℕ) (w : ι → ℂ) : vecNorm2 (A ^ k *ᵥ w) ≤ C ^ k * vecNorm2 w := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hA
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (vecNorm2_mulVec_le _ _).trans (mul_le_mul hA ih (vecNorm2_nonneg _) hC)

lemma vecNorm2_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    vecNorm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecNorm2 (f i) := by
  simp only [vecNorm2_eq_norm, WithLp.toLp_sum]
  exact norm_sum_le _ _

/-- The recursion of Step 2 (proof of Proposition 19.3). -/
lemma recursion_bound {x : ℕ → ℝ} {l : ℕ} {K m : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hx : ∀ k ≤ l, x k ≤ K ^ k * (m + (5 * K) ^ k * ∑ j ∈ Finset.range k, x j)) :
    ∀ k ≤ l, x k ≤ (1 + 5 ^ l * (l + 1)) ^ k * K ^ (k * (k + 1)) * m := by
  set B : ℝ := 1 + 5 ^ l * (l + 1) with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simpa using hx 0 (Nat.zero_le l)
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hsum : ∑ j ∈ Finset.range (n + 1), x j ≤ ((n + 1 : ℕ) : ℝ) * (B ^ n * K ^ (n * (n + 1)) * m) := by
      refine (Finset.sum_le_card_nsmul _ _ (B ^ n * K ^ (n * (n + 1)) * m) fun j hj => ?_).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul])
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine (ih j (Finset.mem_range.1 hj) (by omega)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hB1 hjn)
        (pow_le_pow_right₀ hK (Nat.mul_le_mul hjn (by omega))) (by positivity) (by positivity)) hm
    have hBn : 1 ≤ B ^ n := one_le_pow₀ hB1
    have hexp : K ^ (n + 1) * (5 * K) ^ (n + 1) * K ^ (n * (n + 1)) = 5 ^ (n + 1) * K ^ ((n + 1) * (n + 1 + 1)) := by
      rw [mul_pow, show (n + 1) * (n + 1 + 1) = (n + 1) + (n + 1) + n * (n + 1) by ring, pow_add, pow_add]
      ring
    have h1 : K ^ (n + 1) ≤ K ^ ((n + 1) * (n + 1 + 1)) :=
      pow_le_pow_right₀ hK (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : (5 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ≤ 5 ^ l * (l + 1) := by
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) ?_ (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast le_trans hk (Nat.le_succ l)
    calc x (n + 1) ≤ K ^ (n + 1) * (m + (5 * K) ^ (n + 1) * ∑ j ∈ Finset.range (n + 1), x j) := hx _ hk
      _ ≤ K ^ (n + 1) * (m + (5 * K) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (B ^ n * K ^ (n * (n + 1)) * m))) := by
        gcongr
      _ = K ^ (n + 1) * m + (K ^ (n + 1) * (5 * K) ^ (n + 1) * K ^ (n * (n + 1))) *
          (((n + 1 : ℕ) : ℝ) * B ^ n * m) := by ring
      _ = K ^ (n + 1) * m + K ^ ((n + 1) * (n + 1 + 1)) * ((5 ^ (n + 1) * ((n + 1 : ℕ) : ℝ)) * B ^ n * m) := by
        rw [hexp]
        ring
      _ ≤ K ^ ((n + 1) * (n + 1 + 1)) * (B ^ n * m) +
          K ^ ((n + 1) * (n + 1 + 1)) * ((5 ^ l * (l + 1)) * B ^ n * m) := by
        refine add_le_add (mul_le_mul h1 (le_mul_of_one_le_left hm hBn) hm (by positivity)) ?_
        gcongr
      _ = B ^ (n + 1) * K ^ ((n + 1) * (n + 1 + 1)) * m := by
        rw [pow_succ B, hB]
        ring

/-- The constant `c_l` of Step 2. -/
@[expose] noncomputable def outwardConst (l : ℕ) : ℝ :=
  (5 ^ (l + 1) * ((l + 1) * (1 + 5 ^ l * (l + 1)) ^ l))⁻¹

lemma outwardConst_pos (l : ℕ) : 0 < outwardConst l :=
  inv_pos.2 (mul_pos (by positivity) (mul_pos (by positivity) (pow_pos (by positivity) _)))

/-- **Step 2 of the proof of Proposition 19.3**. -/
lemma exists_outer_large (hH : IsShellSetting H) (hK : 1 ≤ K) (z : ℂ)
    (hA : matOpNorm (ballMatrix H x₀ l z) ≤ 5 * K)
    (hlow : ∀ n : ℕ, n < l → ∀ u : shellSet x₀ n × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress H (shellSet x₀ (n + 1)) (shellSet x₀ n) *ᵥ u))
    (a : ℕ → (shellBall x₀ l × Fin M → ℂ))
    (ha : ∀ k ≤ l, ballMatrix H x₀ l z ^ k *ᵥ a l = a (l - k))
    (h1 : vecNorm2 (ballMatrix H x₀ l z ^ (l + 1) *ᵥ a l) = 1) :
    ∃ j ≤ l, outwardConst l * (K ^ ((l + 1) ^ 2))⁻¹ ≤ vecNorm2 (shellMask x₀ l l (a j)) := by
  set A := ballMatrix H x₀ l z with hAdef
  set v := a l with hv
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (l + 1)) (fun j => vecNorm2 (shellMask x₀ l l (a j)))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos l)⟩
  set m := vecNorm2 (shellMask x₀ l l (a j)) with hm
  have hm0 : 0 ≤ m := vecNorm2_nonneg _
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), ?_⟩
  set x : ℕ → ℝ := fun k => vecNorm2 (shellMask x₀ l (l - k) v) with hx
  have hmask : ∀ n : ℕ, ∀ w : shellBall x₀ l × Fin M → ℂ, vecNorm2 (shellMask x₀ l n w) ≤ vecNorm2 w := by
    intro n w
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun b _ => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [shellMask]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hdec : v = ∑ k ∈ Finset.range (l + 1), shellMask x₀ l (l - k) v := by
    have h := Finset.sum_range_reflect (fun n => shellMask x₀ l n v) (l + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    funext b
    have hb := mem_shellBall.1 b.1.2
    have hb0 : 0 ≤ Site.norm1 (b.1.1 - x₀) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hb0
    rw [Finset.sum_apply, Finset.sum_eq_single n]
    · exact (ite_eq_left hn).symm
    · exact fun p _ hp => ite_eq_right fun k => hp (by omega)
    · exact fun k => absurd (Finset.mem_range.2 (by omega)) k
  have hrec : ∀ k ≤ l, x k ≤ K ^ k * (m + (5 * K) ^ k * ∑ i ∈ Finset.range k, x i) := by
    intro k hk
    set P : (shellBall x₀ l × Fin M → ℂ) → (shellBall x₀ l × Fin M → ℂ) := fun w => shellMask x₀ l l (A ^ k *ᵥ w)
      with hP
    have hPsum : P v = ∑ i ∈ Finset.range (l + 1), P (shellMask x₀ l (l - i) v) := by
      conv_lhs => rw [hdec]
      simp only [hP, Matrix.mulVec_sum]
      funext b
      simp only [shellMask, Finset.sum_apply]
      split_ifs
      · rfl
      · rw [Finset.sum_const_zero]
    have hzero : ∀ i ∈ Finset.range (l + 1), i ∉ Finset.range (k + 1) → P (shellMask x₀ l (l - i) v) = 0 := by
      intro i hi hik
      rw [Finset.mem_range] at hi hik
      funext b
      change (if _ then _ else _) = (0 : ℂ)
      split_ifs with hb
      · exact pow_supp hH z (n := l - i) (fun c hc => ite_eq_right (by omega)) k b (by omega)
      · rfl
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : k + 1 ≤ l + 1)) hzero, Finset.sum_range_succ]
      at hPsum
    have hPk : P (shellMask x₀ l (l - k) v) = P v - ∑ i ∈ Finset.range k, P (shellMask x₀ l (l - i) v) := by
      rw [hPsum, add_sub_cancel_left]
    have hlow' : K⁻¹ ^ k * x k ≤ vecNorm2 (P (shellMask x₀ l (l - k) v)) := by
      have h := outward_pow hH hK0.le z hlow v (l - k) k (by omega)
      rwa [Nat.sub_add_cancel hk] at h
    have hPv : vecNorm2 (P v) ≤ m := by
      have e : P v = shellMask x₀ l l (a (l - k)) := by rw [hP, ← ha k hk]
      rw [e]
      exact hmax _ (Finset.mem_range.2 (by omega))
    have hPi : ∀ i, vecNorm2 (P (shellMask x₀ l (l - i) v)) ≤ (5 * K) ^ k * x i := fun i =>
      (hmask _ _).trans (vecNorm2_pow_le hA k _)
    have h2 : K⁻¹ ^ k * x k ≤ m + (5 * K) ^ k * ∑ i ∈ Finset.range k, x i := by
      refine hlow'.trans ?_
      rw [hPk, Finset.mul_sum]
      exact (vecNorm2_sub_le _ _).trans (add_le_add hPv
        ((vecNorm2_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hPi i)))
    rwa [inv_pow, inv_mul_le_iff₀ (pow_pos hK0 _)] at h2
  have hxk := recursion_bound hK hm0 hrec
  set B : ℝ := 1 + 5 ^ l * (l + 1) with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hvn : vecNorm2 v ≤ ((l + 1 : ℕ) : ℝ) * (B ^ l * K ^ (l * (l + 1)) * m) := by
    conv_lhs => rw [hdec]
    refine (vecNorm2_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ l * K ^ (l * (l + 1)) * m)
      fun k hk => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
    have hkl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine (hxk k hkl).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hB1 hkl)
      (pow_le_pow_right₀ hK (Nat.mul_le_mul hkl (by omega))) (by positivity) (by positivity)) hm0
  have hfin : 1 ≤ (5 * K) ^ (l + 1) * (((l + 1 : ℕ) : ℝ) * (B ^ l * K ^ (l * (l + 1)) * m)) := by
    rw [← h1]
    exact (vecNorm2_pow_le hA _ _).trans (mul_le_mul_of_nonneg_left hvn (by positivity))
  have hpow : K ^ ((l + 1) ^ 2) = K ^ (l + 1) * K ^ (l * (l + 1)) := by
    rw [← pow_add]
    congr 1
    ring
  rw [outwardConst, ← hB, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  refine hfin.trans_eq ?_
  rw [hpow, mul_pow]
  push_cast
  ring

end QD.Shells
