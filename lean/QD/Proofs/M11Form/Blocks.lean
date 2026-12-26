module

public import QD.Proofs.M11Form.Kernel
public import QD.Lib.SchurFourier

/-!
# Lemma 16.5, the decay (16.8) (proof of Lemma 16.5)

For `|k|_∞ ≥ 2` the two boxes are separated in one coordinate `i` by at least `(|k_i| - 1)J`; the displacement of order `200` and
(6.15) give the factor `(|k_i| - 1)^{-200}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Form

variable {Λ : Finset (Fin 3 → ℤ)}

/-- In a partition into consecutive intervals of lengths at least `J`, the sites of the intervals `t` and `t + d` are at least
`(d - 1)J + 1` apart. -/
lemma interval_sep (P : ℤ → Finset ℤ) {J : ℝ}
    (hlen : ∀ m, P m = ∅ ∨ ∃ l h : ℤ, P m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧ ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3)
    (hcons : ∀ m, (P m).Nonempty → (P (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
      P m = Finset.Icc l h ∧ P (m + 1) = Finset.Icc l' h' ∧ l' = h + 1)
    (hconv : ∀ m m' m'', m ≤ m' → m' ≤ m'' → (P m).Nonempty → (P m'').Nonempty → (P m').Nonempty)
    (t : ℤ) (ht : (P t).Nonempty) {d : ℕ} (hd : 1 ≤ d) (htd : (P (t + d)).Nonempty) :
    ∀ x ∈ P t, ∀ y ∈ P (t + d), ((d : ℝ) - 1) * J + 1 ≤ (y : ℝ) - x := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro x hx y hy
    rw [Nat.cast_one] at htd hy
    obtain ⟨l, h, l', h', e1, e2, e3⟩ := hcons t ht htd
    rw [e1, Finset.mem_Icc] at hx
    rw [e2, Finset.mem_Icc] at hy
    have h1 : x + 1 ≤ y := by omega
    have h2 : (x : ℝ) + 1 ≤ y := by exact_mod_cast h1
    rw [Nat.cast_one, sub_self, zero_mul, zero_add]
    linarith
  | succ d hd ih =>
    intro x hx y hy
    have hstep : t + ((d + 1 : ℕ) : ℤ) = t + d + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [hstep] at htd hy
    have hmid : (P (t + d)).Nonempty := hconv t (t + d) (t + d + 1) (by omega) (by omega) ht htd
    obtain ⟨l, h, l', h', e1, e2, e3⟩ := hcons (t + d) hmid htd
    have hlh : l ≤ h := by
      rw [e1] at hmid
      exact Finset.nonempty_Icc.1 hmid
    have h1 := ih hmid x hx l (by rw [e1]; exact Finset.left_mem_Icc.2 hlh)
    have h2 : J ≤ ((h - l + 1 : ℤ) : ℝ) := by
      rcases hlen (t + d) with h0 | ⟨a, b, e, hJ, -⟩
      · rw [h0] at hmid
        exact absurd hmid Finset.not_nonempty_empty
      · have hab : a ≤ b := by
          rw [e] at hmid
          exact Finset.nonempty_Icc.1 hmid
        have heq : Finset.Icc a b = Finset.Icc l h := e.symm.trans e1
        have h3 := congrArg Finset.card heq
        rw [Int.card_Icc, Int.card_Icc] at h3
        have h4 : b - a + 1 = h - l + 1 := by omega
        rwa [h4] at hJ
    have h3 : h + 1 ≤ y := by
      rw [e2, Finset.mem_Icc] at hy
      omega
    have h4 : (h : ℝ) + 1 ≤ y := by exact_mod_cast h3
    push_cast at h2 ⊢
    linarith

/-- The Euclidean norm of a site is at most twice its largest coordinate. -/
lemma siteNorm_le (k : Fin 3 → ℤ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |(k i : ℝ)| ≤ d) : Site.norm k ≤ 2 * d := by
  rw [Site.norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_left (mul_nonneg zero_le_two hd)).2 ?_
  have h1 : ∀ i : Fin 3, ‖(Site.toE k) i‖ ^ 2 ≤ d ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact h i
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg d)

/-- A block of a matrix has at most its norm. -/
lemma norm_block_le (R : Matrix Λ Λ ℂ) (Q Q' : Finset (Fin 3 → ℤ)) :
    ‖Matrix.of fun x y : Λ => if x.1 ∈ Q ∧ y.1 ∈ Q' then R x y else 0‖ ≤ ‖R‖ := by
  have e : (Matrix.of fun x y : Λ => if x.1 ∈ Q ∧ y.1 ∈ Q' then R x y else 0) =
      Matrix.diagonal (fun x : Λ => if x.1 ∈ Q then 1 else 0) * R *
        Matrix.diagonal (fun y : Λ => if y.1 ∈ Q' then 1 else 0) := by
    ext x y
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_and]
    split_ifs <;> simp
  rw [e]
  exact QD.Lib.SchurFourier.norm_diag_mul_diag_le _ _ (fun x => by split_ifs <;> simp)
    (fun x => by split_ifs <;> simp) R

/-- The decay of the blocks of a matrix with bounded commutators of order `200`. -/
lemma block_bound (hMI : QD.M2Interp.Stmt) : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (J ρ β : ℝ), 0 < J →
    1 ≤ J → ∀ R : Matrix Λ Λ ℂ, ‖R‖ ≤ ρ → (∀ i, ‖dpow (coordW J i) 200 R‖ ≤ β) →
    ∀ π : Fin 3 → ℤ → Finset ℤ,
      (∀ i m, π i m = ∅ ∨ ∃ l h : ℤ, π i m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧
        ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3) →
      (∀ i m, (π i m).Nonempty → (π i (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
        π i m = Finset.Icc l h ∧ π i (m + 1) = Finset.Icc l' h' ∧ l' = h + 1) →
      (∀ i m m' m'', m ≤ m' → m' ≤ m'' → (π i m).Nonempty → (π i m'').Nonempty → (π i m').Nonempty) →
      let Q : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) := fun m => Fintype.piFinset fun i => π i (m i)
      ∀ m k : Fin 3 → ℤ, (Q m).Nonempty → (Q (m + k)).Nonempty →
        ‖Matrix.of fun x y : Λ => if x.1 ∈ Q m ∧ y.1 ∈ Q (m + k) then R x y else 0‖ ≤
          max (Cs * β * 5 ^ 200) (ρ * 3 ^ 200) * ((1 + Site.norm k) ^ 200)⁻¹ := by
  obtain ⟨Cs, hCs, h⟩ := hMI 200 (by norm_num)
  refine ⟨Cs, hCs, fun Λ J ρ β hJ hJ1 R hR hdR π hlen hcons hconv => ?_⟩
  intro Q m k hm hmk
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hR
  have hk0 : 0 ≤ Site.norm k := norm_nonneg _
  have hw : 0 < (1 + Site.norm k) ^ 200 := pow_pos (by linarith) _
  rw [← div_eq_mul_inv, le_div_iff₀ hw]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (k i).natAbs) Finset.univ_nonempty
  set d := (k i).natAbs with hd
  have hkd : ∀ j, |(k j : ℝ)| ≤ (d : ℝ) := by
    intro j
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hi j (Finset.mem_univ j)
  have hnk := siteNorm_le k d (Nat.cast_nonneg _) hkd
  rcases le_or_gt d 1 with hd1 | hd2
  · have h3 : 1 + Site.norm k ≤ 3 := by
      have : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
      linarith
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul ((norm_block_le R _ _).trans hR) (pow_le_pow_left₀ (by linarith) h3 200) hw.le hρ
  · have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    set e : ℝ := (d : ℝ) - 1 with he
    have he0 : 0 < e := by linarith
    have hne : ∀ (m' : Fin 3 → ℤ), (Q m').Nonempty → ∀ j, (π j (m' j)).Nonempty := by
      intro m' hm' j
      exact Fintype.piFinset_nonempty.1 hm' j
    have hbox : ∀ (m' : Fin 3 → ℤ), (Q m').Nonempty → IsBox (Q m') := by
      intro m' hm'
      have h1 : ∀ j, ∃ l h : ℤ, π j (m' j) = Finset.Icc l h ∧ l ≤ h := by
        intro j
        have h2 := hne m' hm' j
        rcases hlen j (m' j) with h0 | ⟨l, h, e', -, -⟩
        · rw [h0] at h2
          exact absurd h2 Finset.not_nonempty_empty
        · rw [e'] at h2
          exact ⟨l, h, e', Finset.nonempty_Icc.1 h2⟩
      choose l u hlu hle using h1
      refine ⟨l, u, hle, ?_⟩
      change Fintype.piFinset (fun j => π j (m' j)) = Finset.Icc l u
      rw [Pi.Icc_eq]
      exact congrArg _ (funext hlu)
    have hsep : ∀ x ∈ Q m, ∀ y ∈ Q (m + k), e * J ≤ |((x i - y i : ℤ) : ℝ)| := by
      intro x hx y hy
      have hxi := Fintype.mem_piFinset.1 hx i
      have hyi := Fintype.mem_piFinset.1 hy i
      rw [Pi.add_apply] at hyi
      have hmi := hne m hm i
      have hmki := hne (m + k) hmk i
      rw [Pi.add_apply] at hmki
      rw [Int.cast_sub]
      rcases Int.natAbs_eq (k i) with hpos | hneg
      · rw [← hd] at hpos
        rw [hpos] at hyi hmki
        have h1 := interval_sep (π i) (hlen i) (hcons i) (hconv i) (m i) hmi (d := d) (by omega) hmki _ hxi _ hyi
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [← hd] at hneg
        rw [hneg] at hyi hmki
        have hmi' : m i + -(d : ℤ) + d = m i := by omega
        have h1 := interval_sep (π i) (hlen i) (hcons i) (hconv i) (m i + -(d : ℤ)) hmki (d := d) (by omega)
          (by rwa [hmi']) _ hyi _ (by rw [hmi']; exact hxi)
        exact le_trans (by linarith) (le_abs_self _)
    have h1 := ((h Λ Λ (fun x => x.1) (fun x => x.1) R).2.2 (Q m) (Q (m + k)) i (e * J) (hbox m hm) (hbox _ hmk)
      (mul_pos he0 hJ) hsep).1
    have hD : (Matrix.of fun x y : Λ => (displacementMonomial (Pi.single i 200) (x.1 - y.1) : ℂ) * R x y) =
        ((J : ℂ) ^ 200) • dpow (coordW J i) 200 R := by
      ext x y
      have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
      rw [Matrix.of_apply, Matrix.smul_apply, dpow, Matrix.of_apply, smul_eq_mul, coordW_sub,
        QD.Lib.displacementMonomial_single, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hJc),
        Int.cast_pow, Pi.sub_apply]
    have hDn : ‖Matrix.of fun x y : Λ => (displacementMonomial (Pi.single i 200) (x.1 - y.1) : ℂ) * R x y‖ ≤
        J ^ 200 * β := by
      rw [hD, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hJ.le]
      exact mul_le_mul_of_nonneg_left (hdR i) (pow_nonneg hJ.le _)
    have hb : (e * J) ^ (-((200 : ℕ) : ℝ)) = (e ^ 200)⁻¹ * (J ^ 200)⁻¹ := by
      rw [Real.rpow_neg (mul_pos he0 hJ).le, Real.rpow_natCast, mul_pow, mul_inv]
    have h2 : ‖Matrix.of fun x y : Λ => if x.1 ∈ Q m ∧ y.1 ∈ Q (m + k) then R x y else 0‖ ≤
        Cs * β * (e ^ 200)⁻¹ := by
      refine h1.trans ?_
      rw [hb]
      refine (mul_le_mul_of_nonneg_left hDn (mul_nonneg hCs.le
        (mul_nonneg (inv_nonneg.2 (pow_nonneg he0.le _)) (inv_nonneg.2 (pow_nonneg hJ.le _))))).trans_eq ?_
      have hJp : J ^ 200 ≠ 0 := pow_ne_zero _ hJ.ne'
      generalize J ^ 200 = y at hJp ⊢
      generalize (e ^ 200)⁻¹ = x
      linear_combination (Cs * β * x) * inv_mul_cancel₀ hJp
    have h3 : 1 + Site.norm k ≤ 5 * e := by linarith
    have hβ : 0 ≤ β := (norm_nonneg _).trans (hdR i)
    refine le_trans ?_ (le_max_left _ _)
    refine (mul_le_mul h2 (pow_le_pow_left₀ (by linarith) h3 200) hw.le
      (mul_nonneg (mul_nonneg hCs.le hβ) (inv_nonneg.2 (pow_nonneg he0.le _)))).trans_eq ?_
    have hep : e ^ 200 ≠ 0 := pow_ne_zero _ he0.ne'
    rw [mul_pow]
    generalize e ^ 200 = y at hep ⊢
    generalize (5 : ℝ) ^ 200 = c
    linear_combination (Cs * β * c) * inv_mul_cancel₀ hep

end QD.M11Form
