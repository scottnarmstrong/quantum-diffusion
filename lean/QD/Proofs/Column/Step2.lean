module

public import QD.Proofs.Column.Psi
public import QD.Proofs.Column.Bounds
public import QD.Proofs.Column.Mixed

/-!
# Lemma 8.19: Step 2, the mixed splits for the continuation

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cut `c` of Step 2 (proof of Lemma 8.19), for a family of order `q`. -/
noncomputable def mixedCut (Cw : ℝ) (q : ℕ) : ℝ :=
  (100 * 24 * (1 + Cw) * 3 ^ q)⁻¹

/-- The constant in front of `(h / h_d)^{198}` in Step 2 (proof of Lemma 8.19). -/
noncomputable def mixedConst (Csep Cw : ℝ) (q : ℕ) : ℝ :=
  49 * 25 ^ 6 * 2 ^ 200 * Csep * (Cw + 1) * (mixedCut Cw q)⁻¹ ^ (2 * q + 214)

/-- **Step 2** (proof of Lemma 8.19): for the continuation a mixed split with no middle factor is at most `3^{-2q} h⁴ U`, once
the
constant `C_f` of the family is large. -/
lemma psiTerm_mixed_cont {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn1 : 1 ≤ n) {c : Cond} (hcn : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {r h U J Csep Cw cw Cf : ℝ} (eγ : γ = fun j => r ^ j) (hh1 : 1 ≤ h)
    (hCf1 : 1 ≤ Cf) (hr : h * Cf ≤ r) (hJr : J ≤ 2 * r) (hCw : 1 ≤ Cw) (hCsep : 0 < Csep) (hU0 : 0 < U) {q topq : ℕ}
    (hC : max 1 (2 * 9 ^ q * mixedConst Csep Cw q) ≤ Cf) (htopq : q ≤ topq)
    (hW0 : ∀ x, 0 ≤ M4.weightField (walkMatrix c Λ) g₀ x)
    (hemp : M4.EmpiricalBounds Cw cw n J (walkMatrix c Λ) g₀)
    (htest : ∑ y, M3.columnWeight G x₀ ψ y ^ 2 ≤ r * U ^ 2)
    (hPsiB : ∀ j₁ j₃ : Fin 3 → ℕ, multiIndexAbs j₁ ≤ topq → multiIndexAbs j₃ ≤ topq →
      M4.psiTerm (walkMatrix c Λ) g₀ G x₀ ψ γ j₁ 0 j₃ ≤ (24 * (1 + Cw) * h ^ 2) ^ 2 * U)
    (hbox : ∀ Q Q' : Finset (Fin 3 → ℤ), IsBox Q → IsBox Q' → Q ⊆ Λ → Q' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Q, ∀ y ∈ Q', d ≤ (supDist x y : ℝ)) →
      ‖Matrix.diagonal (indicator Q : Λ → ℂ) * twoRes G Gᴴ * Matrix.diagonal (indicator Q' : Λ → ℂ)‖ ≤
        Csep * h ^ 2 * (1 + d / h) ^ (-200 : ℤ))
    (k₁ k₃ : Fin 3 → ℕ) (hk13 : multiIndexAbs k₁ + multiIndexAbs k₃ = q) (hk1 : 1 ≤ multiIndexAbs k₁)
    (hk3 : 1 ≤ multiIndexAbs k₃) :
    M4.psiTerm (walkMatrix c Λ) g₀ G x₀ ψ γ k₁ 0 k₃ ≤ h ^ 4 * U / 9 ^ q := by
  have hh0 : 0 < h := one_pos.trans_le hh1
  have hhr : h ≤ r := (le_mul_of_one_le_right hh0.le hCf1).trans hr
  have hr0 : 0 < r := hh0.trans_le hhr
  have hr1 : 1 ≤ r := hh1.trans hhr
  set S := walkMatrix c Λ with hS
  have hSsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcn hdeg
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  set W : Λ → ℝ := M4.weightField S g₀ with hW
  set p : Λ → ℝ := fun y => M3.columnWeight G x₀ ψ y with hp
  have hp0 : ∀ y, 0 ≤ p y := QD.Lib.columnWeight_nonneg G x₀ ψ
  set X : Λ → Λ → ℝ := fun x y => blockSq G x y with hXdef
  have hX0 : ∀ x y, 0 ≤ X x y := fun x y => blockSq_nonneg G x y
  have hXc : ∀ x y, twoRes G Gᴴ x y = (X x y : ℂ) := fun x y => twoRes_conjTranspose G x y
  set Ψ : (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun j₁ j₂ j₃ => M4.psiTerm S g₀ G x₀ ψ γ j₁ j₂ j₃ with hΨ
  change Ψ k₁ 0 k₃ ≤ h ^ 4 * U / 9 ^ q
  set cq : ℝ := mixedCut Cw q with hcq
  have h3q : (1 : ℝ) ≤ 3 ^ q := one_le_pow₀ (by norm_num)
  have hden : 1 ≤ 100 * 24 * (1 + Cw) * 3 ^ q :=
    one_le_mul_of_one_le_of_one_le (by linarith) h3q
  have hc0 : 0 < cq := inv_pos.2 (lt_of_lt_of_le one_pos hden)
  have hcle : cq ≤ 1 := inv_le_one_of_one_le₀ hden
  have hΨl : ∀ j₁ j₃ : Fin 3 → ℕ, Ψ j₁ 0 j₃ =
      ∑ x, ∑ y, ∑ y', W x * X x y * S y y' * p y' * leg r j₁ (x.1 - y.1) * leg r j₃ (y'.1 - x₀.1) := by
    intro j₁ j₃
    change M4.psiTerm S g₀ G x₀ ψ γ j₁ 0 j₃ = _
    rw [psiTerm_zero_eq S g₀ G x₀ ψ hγ0]
    simp only [eγ, leg]
    rfl
  set Bw : ℝ := 24 * (1 + Cw) * h ^ 2 with hBw
  have hBw0 : 0 ≤ Bw := mul_nonneg (by linarith) (sq_nonneg _)
  have hsingle : ∀ i : Fin 3, multiIndexAbs (Pi.single i q) = q := fun i => by simp [multiIndexAbs]
  set A : Finset Λ := Finset.univ.filter (fun x : Λ => (supDist x.1 x₀.1 : ℝ) ≤ 2 * r / cq + 1) with hA
  have hAmem : ∀ x : Λ, x ∈ A ↔ (supDist x.1 x₀.1 : ℝ) ≤ 2 * r / cq + 1 := fun x => by simp [hA]
  set Far : ℝ := ∑ x ∈ A, ∑ y ∈ A, (if cq * r < (supDist x.1 y.1 : ℝ) then W x * X x y * (S *ᵥ p) y else 0) with hFar
  -- the pointwise cut, summed
  have hcut : Ψ k₁ 0 k₃ ≤ cq ^ 2 * (∑ i : Fin 3, Ψ (Pi.single i q) 0 k₃) +
      cq ^ 2 * (∑ i : Fin 3, Ψ k₁ 0 (Pi.single i q)) + cq ^ 2 * Ψ 0 0 k₃ + (cq ^ (2 * q))⁻¹ * Far := by
    set μ : Λ → Λ → Λ → ℝ := fun x y y' => W x * X x y * S y y' * p y' with hμ
    have hμ0 : ∀ x y y', 0 ≤ μ x y y' := fun x y y' =>
      mul_nonneg (mul_nonneg (mul_nonneg (hW0 _) (hX0 _ _)) (hSnn _ _)) (hp0 _)
    have hpt : ∀ x y y', μ x y y' * (leg r k₁ (x.1 - y.1) * leg r k₃ (y'.1 - x₀.1)) ≤
        μ x y y' * (cq ^ 2 * (∑ i : Fin 3, leg r (Pi.single i q) (x.1 - y.1) * leg r k₃ (y'.1 - x₀.1)) +
          cq ^ 2 * (∑ i : Fin 3, leg r k₁ (x.1 - y.1) * leg r (Pi.single i q) (y'.1 - x₀.1)) +
          cq ^ 2 * leg r k₃ (y'.1 - x₀.1) +
          (if x ∈ A ∧ y ∈ A ∧ cq * r < (supDist x.1 y.1 : ℝ) then (cq ^ (2 * q))⁻¹ else 0)) := by
      intro x y y'
      by_cases hS : S y y' = 0
      · have e : μ x y y' = 0 := by simp [hμ, hS]
        rw [e, zero_mul, zero_mul]
      have hyy := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero (cf := c) y y' hS
      have h8 := legs_cut hr0 hc0 hcle hk13 hk1 hk3 x.1 y.1 y'.1 x₀.1 hyy
      simp only [← hAmem] at h8
      exact mul_le_mul_of_nonneg_left h8 (hμ0 _ _ _)
    have h9 := Finset.sum_le_sum (s := Finset.univ) fun x _ => Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      Finset.sum_le_sum (s := Finset.univ) fun y' _ => hpt x y y'
    have hL1' : ∑ x, ∑ y, ∑ y', μ x y y' * (leg r k₁ (x.1 - y.1) * leg r k₃ (y'.1 - x₀.1)) = Ψ k₁ 0 k₃ := by
      rw [hΨl]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
        rw [hμ]
        ring
    have hfarsum : ∑ x, ∑ y, ∑ y', μ x y y' *
        (if x ∈ A ∧ y ∈ A ∧ cq * r < (supDist x.1 y.1 : ℝ) then (cq ^ (2 * q))⁻¹ else 0) ≤
        (cq ^ (2 * q))⁻¹ * Far := by
      have h10 : ∀ x y, ∑ y', μ x y y' *
          (if x ∈ A ∧ y ∈ A ∧ cq * r < (supDist x.1 y.1 : ℝ) then (cq ^ (2 * q))⁻¹ else 0) =
          (cq ^ (2 * q))⁻¹ * (if x ∈ A then if y ∈ A then
            (if cq * r < (supDist x.1 y.1 : ℝ) then W x * X x y * (S *ᵥ p) y else 0) else 0 else 0) := by
        intro x y
        by_cases hx : x ∈ A
        swap
        · simp [hx]
        by_cases hy : y ∈ A
        swap
        · simp [hy]
        by_cases hd' : cq * r < (supDist x.1 y.1 : ℝ)
        swap
        · simp [hd']
        simp only [hx, hy, hd', and_self, ite_true, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by
          rw [hμ]
          ring
      refine le_of_eq ?_
      simp only [h10, ← Finset.mul_sum]
      congr 1
      rw [hFar]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have hexp : ∑ x, ∑ y, ∑ y', μ x y y' *
        (cq ^ 2 * (∑ i : Fin 3, leg r (Pi.single i q) (x.1 - y.1) * leg r k₃ (y'.1 - x₀.1)) +
          cq ^ 2 * (∑ i : Fin 3, leg r k₁ (x.1 - y.1) * leg r (Pi.single i q) (y'.1 - x₀.1)) +
          cq ^ 2 * leg r k₃ (y'.1 - x₀.1) +
          (if x ∈ A ∧ y ∈ A ∧ cq * r < (supDist x.1 y.1 : ℝ) then (cq ^ (2 * q))⁻¹ else 0)) =
        cq ^ 2 * (∑ i : Fin 3, Ψ (Pi.single i q) 0 k₃) + cq ^ 2 * (∑ i : Fin 3, Ψ k₁ 0 (Pi.single i q)) +
          cq ^ 2 * Ψ 0 0 k₃ + ∑ x, ∑ y, ∑ y', μ x y y' *
            (if x ∈ A ∧ y ∈ A ∧ cq * r < (supDist x.1 y.1 : ℝ) then (cq ^ (2 * q))⁻¹ else 0) := by
      have h00 : ∀ d : Fin 3 → ℤ, leg r 0 d = 1 := fun d => by simp [leg, displacementMonomial, multiIndexAbs]
      simp only [hΨl, h00, mul_one, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      simp only [hμ]
      ring
    rw [hL1', hexp] at h9
    linarith only [h9, hfarsum]
  -- the middle box
  have hfar : Far ≤ (25 / cq ^ 2) ^ 6 *
      (√(∑ x ∈ A, W x ^ 2) * (Csep * h ^ 2 * (1 + cq * r / 2 / h) ^ (-200 : ℤ)) * √(∑ y, (S *ᵥ p) y ^ 2)) := by
    have hMb : 0 ≤ Csep * h ^ 2 * (1 + cq * r / 2 / h) ^ (-200 : ℤ) := by
      have : 0 ≤ cq * r / 2 / h := by positivity
      positivity
    have hΛbox : IsBox Λ := by
      obtain ⟨a0, ea⟩ := hΛ
      refine ⟨fun i => a0 i + 1, fun i => a0 i + n, fun i => ?_, ea⟩
      change a0 i + 1 ≤ a0 i + (n : ℤ)
      omega
    refine sum_far_pairs_le hΛbox x₀ hr0 hc0 hcle hr1 hMb X hX0 W (S *ᵥ p) hW0
      (fun y => Finset.sum_nonneg fun y' _ => mul_nonneg (hSnn _ _) (hp0 _)) A hAmem ?_
    intro Q Q' hQ hQ' hQs hQs' hsepQ
    have h9 := hbox Q Q' hQ hQ' hQs hQs' (cq * r / 2) (by positivity) hsepQ
    exact box_bilinear_le (twoRes G Gᴴ) X hXc Q Q' h9 W (S *ᵥ p)
  -- the empirical weights
  have hsumW : ∑ x ∈ A, W x ^ 2 ≤ (Cw + 1) ^ 2 * A.card := by
    obtain ⟨-, hcw0, hcw1, hemp'⟩ := hemp
    obtain ⟨a0, ea⟩ := hΛ
    set Rr : ℤ := ⌊2 * r / cq + 1⌋ with hRr
    have hR00 : 0 ≤ Rr := Int.floor_nonneg.2 (by positivity)
    set lo : Fin 3 → ℤ := (fun i => a0 i + 1) ⊔ fun i => x₀.1 i - Rr with hlo
    set hi : Fin 3 → ℤ := (fun i => a0 i + n) ⊓ fun i => x₀.1 i + Rr with hhi
    have hx0 : ∀ i, a0 i + 1 ≤ x₀.1 i ∧ x₀.1 i ≤ a0 i + n := by
      have h8 : x₀.1 ∈ cube a0 n := ea ▸ x₀.2
      exact (QD.Lib.Box.mem_box_iff _ _ _).1 h8
    have hmemQ : ∀ z : Fin 3 → ℤ, z ∈ box lo hi ↔
        z ∈ Λ ∧ ∀ i, x₀.1 i - Rr ≤ z i ∧ z i ≤ x₀.1 i + Rr := by
      intro z
      have hz : z ∈ Λ ↔ ∀ i, a0 i + 1 ≤ z i ∧ z i ≤ a0 i + n := by
        rw [← QD.Lib.Box.mem_box_iff (fun i => a0 i + 1) (fun i => a0 i + n)]
        change z ∈ Λ ↔ z ∈ cube a0 n
        rw [← ea]
      rw [QD.Lib.Box.mem_box_iff, hz]
      simp only [hlo, hhi, Pi.sup_apply, Pi.inf_apply, sup_le_iff, le_inf_iff]
      exact ⟨fun h8 => ⟨fun i => ⟨(h8 i).1.1, (h8 i).2.1⟩, fun i => ⟨(h8 i).1.2, (h8 i).2.2⟩⟩,
        fun h8 i => ⟨⟨(h8.1 i).1, (h8.2 i).1⟩, (h8.1 i).2, (h8.2 i).2⟩⟩
    have hAQ : A = Finset.univ.filter (fun x : Λ => x.1 ∈ box lo hi) := by
      ext x
      rw [hAmem, Finset.mem_filter, hmemQ]
      have h8 : (supDist x.1 x₀.1 : ℝ) ≤ 2 * r / cq + 1 ↔ (supDist x.1 x₀.1 : ℤ) ≤ Rr := by
        rw [hRr, Int.le_floor, Int.cast_natCast]
      rw [h8]
      simp only [Finset.mem_univ, true_and, x.2]
      constructor
      · intro h9 i
        have h10 : (x.1 i - x₀.1 i).natAbs ≤ supDist x.1 x₀.1 :=
          Finset.le_sup (f := fun i => (x.1 i - x₀.1 i).natAbs) (Finset.mem_univ i)
        omega
      · intro h9
        have h10 : supDist x.1 x₀.1 ≤ Rr.toNat := Finset.sup_le fun i _ => by
          have := h9 i
          omega
        omega
    have hlohi : lo ≤ hi := by
      intro i
      have h8 := hx0 i
      simp only [hlo, hhi, Pi.sup_apply, Pi.inf_apply]
      exact le_inf (sup_le (by omega) (by omega)) (sup_le (by omega) (by omega))
    have hQsub : box lo hi ⊆ Λ := fun z hz => ((hmemQ z).1 hz).1
    have hJR : J ≤ (Rr : ℝ) + 1 := by
      have h8 : 2 * r / cq + 1 < (Rr : ℝ) + 1 := Int.lt_floor_add_one _
      have h9 : 2 * r ≤ 2 * r / cq := by
        rw [le_div_iff₀ hc0]
        exact mul_le_of_le_one_right (by positivity) hcle
      linarith
    have hsides : IsBoxWithSidesAtLeast (min (n : ℝ) J) (box lo hi) := by
      refine ⟨lo, hi, hlohi, rfl, fun i => ?_⟩
      have h8 : min (n : ℤ) (Rr + 1) ≤ boxSide lo hi i := by
        have h9 := hx0 i
        simp only [boxSide, hlo, hhi, Pi.sup_apply, Pi.inf_apply]
        omega
      have h10 : min (n : ℝ) ((Rr : ℝ) + 1) ≤ (boxSide lo hi i : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 h8
        push_cast at this
        exact this
      exact (min_le_min le_rfl hJR).trans h10
    have hrms := (hemp' _ hQsub hsides).2
    have hcard : A.card = (box lo hi).card := by
      rw [hAQ]
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
        (fun x _ y _ e => Subtype.ext e) fun z hz => ⟨⟨z, hQsub hz⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hz⟩
    refine sum_sq_le_of_rms A W (fun x _ => hW0 x) (by linarith) ?_
    have h11 := (Real.sqrt_le_left hcw0.le).1 hrms
    have h12 : boxMean (box lo hi) (fun x => max (W x - Cw) 0 ^ 2) ≤ 1 :=
      h11.trans (pow_le_one₀ hcw0.le hcw1)
    rw [boxMean, ← hAQ, ← hcard] at h12
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [Finset.card_eq_zero.1 h0]
      simp
    · rw [div_le_one (by exact_mod_cast h0)] at h12
      exact h12
  have hAcard : (A.card : ℝ) ≤ (7 * r / cq) ^ 3 := by
    set Rr : ℤ := ⌊2 * r / cq + 1⌋ with hRr
    have hR00 : 0 ≤ Rr := Int.floor_nonneg.2 (by positivity)
    have hmaps : A.card ≤ (Fintype.piFinset fun i : Fin 3 => Finset.Icc (x₀.1 i - Rr) (x₀.1 i + Rr)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) (fun x _ y _ e => Subtype.ext e)
      have h8 : (supDist x.1 x₀.1 : ℤ) ≤ Rr := by
        rw [hRr, Int.le_floor, Int.cast_natCast]
        exact (hAmem x).1 hx
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have h10 : (x.1 i - x₀.1 i).natAbs ≤ supDist x.1 x₀.1 :=
        Finset.le_sup (f := fun i => (x.1 i - x₀.1 i).natAbs) (Finset.mem_univ i)
      rw [Finset.mem_Icc]
      dsimp only
      omega
    have e : ∀ i : Fin 3, (Finset.Icc (x₀.1 i - Rr) (x₀.1 i + Rr)).card = (2 * Rr + 1).toNat := fun i => by
      rw [Int.card_Icc]
      congr 1
      ring
    rw [Fintype.card_piFinset] at hmaps
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmaps
    have h11 : (((2 * Rr + 1).toNat : ℕ) : ℝ) = 2 * (Rr : ℝ) + 1 := by
      have : ((2 * Rr + 1).toNat : ℤ) = 2 * Rr + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h12 : (A.card : ℝ) ≤ (((2 * Rr + 1).toNat : ℕ) : ℝ) ^ 3 := by exact_mod_cast hmaps
    rw [h11] at h12
    have h13 : (Rr : ℝ) ≤ 2 * r / cq + 1 := Int.floor_le _
    have h14 : (0 : ℝ) ≤ 2 * (Rr : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Rr := by exact_mod_cast hR00
      linarith
    have h15 : 1 ≤ r / cq := by
      rw [one_le_div₀ hc0]
      linarith
    refine h12.trans (pow_le_pow_left₀ h14 ?_ 3)
    have e1 : 2 * r / cq = 2 * (r / cq) := by ring
    have e2 : 7 * r / cq = 7 * (r / cq) := by ring
    rw [e2]
    rw [e1] at h13
    linarith
  have hsumSp : ∑ y, (S *ᵥ p) y ^ 2 ≤ r * U ^ 2 :=
    (sum_mulVec_sq_le S hSsymm hSnn hSrow p).trans
      (htest)
  have hroot : √(∑ x ∈ A, W x ^ 2) * √(∑ y, (S *ᵥ p) y ^ 2) ≤ (Cw + 1) * (49 * r ^ 2 / cq ^ 2) * U := by
    have h7c : 1 ≤ 7 / cq := by
      rw [one_le_div₀ hc0]
      linarith
    have h8 : √(∑ x ∈ A, W x ^ 2) ≤ (Cw + 1) * √((7 * r / cq) ^ 3) := by
      rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (by positivity)]
      exact hsumW.trans (mul_le_mul_of_nonneg_left hAcard (sq_nonneg _))
    have h9 : √(∑ y, (S *ᵥ p) y ^ 2) ≤ √r * U := by
      rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hU0.le), mul_pow, Real.sq_sqrt hr0.le]
      exact hsumSp
    have h10 : √((7 * r / cq) ^ 3) * √r ≤ 49 * r ^ 2 / cq ^ 2 := by
      have e : (7 * r / cq) ^ 3 * r = (7 * r / cq * r) ^ 2 * (7 / cq) := by ring
      rw [← Real.sqrt_mul (by positivity), e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h11 : √(7 / cq) ≤ 7 / cq := by
        rw [Real.sqrt_le_left (by positivity)]
        exact le_self_pow₀ h7c two_ne_zero
      refine (mul_le_mul_of_nonneg_left h11 (by positivity)).trans_eq ?_
      ring
    refine (mul_le_mul h8 h9 (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).trans ?_
    have h12 := mul_le_mul_of_nonneg_left h10 (mul_nonneg (by linarith : (0 : ℝ) ≤ Cw + 1) hU0.le)
    linarith only [h12]
  have hdec : (1 + cq * r / 2 / h) ^ (-200 : ℤ) ≤ 2 ^ 200 * (cq⁻¹) ^ 200 * (h / r) ^ 200 := by
    have h8 : 0 < cq * r / 2 / h := by positivity
    rw [zpow_neg]
    have h9 : (cq * r / 2 / h) ^ 200 ≤ (1 + cq * r / 2 / h) ^ 200 :=
      pow_le_pow_left₀ h8.le (by linarith) _
    refine (inv_anti₀ (pow_pos h8 _) h9).trans_eq ?_
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hfarfin : (cq ^ (2 * q))⁻¹ * Far ≤ mixedConst Csep Cw q * (h / r) ^ 198 * (h ^ 4 * U) := by
    have h8 : √(∑ x ∈ A, W x ^ 2) * (Csep * h ^ 2 * (1 + cq * r / 2 / h) ^ (-200 : ℤ)) * √(∑ y, (S *ᵥ p) y ^ 2) ≤
        ((Cw + 1) * (49 * r ^ 2 / cq ^ 2) * U) * (Csep * h ^ 2 * (2 ^ 200 * (cq⁻¹) ^ 200 * (h / r) ^ 200)) := by
      have h9 : 0 ≤ (1 + cq * r / 2 / h) ^ (-200 : ℤ) := by
        have : 0 ≤ cq * r / 2 / h := by positivity
        positivity
      rw [mul_right_comm]
      exact mul_le_mul hroot (mul_le_mul_of_nonneg_left hdec (by positivity)) (by positivity)
        (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hU0.le)
    have h10 := mul_le_mul_of_nonneg_left (hfar.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
      (inv_nonneg.2 (pow_nonneg hc0.le (2 * q)))
    refine h10.trans_eq ?_
    have e3 : r ^ 2 * (h / r) ^ 200 = h ^ 2 * (h / r) ^ 198 := by
      rw [show (200 : ℕ) = 198 + 2 from rfl, pow_add, div_pow h r 2]
      field_simp
    have e4 : (cq⁻¹) ^ (2 * q + 214) = (cq ^ (2 * q))⁻¹ * (cq⁻¹) ^ 12 * (cq⁻¹) ^ 2 * (cq⁻¹) ^ 200 := by
      rw [← inv_pow cq (2 * q), ← pow_add, ← pow_add, ← pow_add]
    have e5 : (25 / cq ^ 2) ^ 6 = 25 ^ 6 * (cq⁻¹) ^ 12 := by
      rw [div_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    have e6 : 49 * r ^ 2 / cq ^ 2 = 49 * r ^ 2 * (cq⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    have e2 : mixedConst Csep Cw q = 49 * 25 ^ 6 * 2 ^ 200 * Csep * (Cw + 1) * (cq⁻¹) ^ (2 * q + 214) := rfl
    rw [e2, e4, e5, e6]
    calc (cq ^ (2 * q))⁻¹ * (25 ^ 6 * (cq⁻¹) ^ 12 * ((Cw + 1) * (49 * r ^ 2 * (cq⁻¹) ^ 2) * U *
          (Csep * h ^ 2 * (2 ^ 200 * (cq⁻¹) ^ 200 * (h / r) ^ 200))))
        = 49 * 25 ^ 6 * 2 ^ 200 * Csep * (Cw + 1) *
            ((cq ^ (2 * q))⁻¹ * (cq⁻¹) ^ 12 * (cq⁻¹) ^ 2 * (cq⁻¹) ^ 200) *
            (r ^ 2 * (h / r) ^ 200) * (h ^ 2 * U) := by ring
      _ = _ := by rw [e3]; ring
  have hKfr : mixedConst Csep Cw q * (h / r) ^ 198 ≤ (2 * 9 ^ q)⁻¹ := by
    have hKf0 : 0 ≤ mixedConst Csep Cw q := by
      have h8 : 0 ≤ cq⁻¹ := inv_nonneg.2 hc0.le
      have h9 : 0 ≤ Cw + 1 := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCsep.le) h9) (pow_nonneg h8 _)
    have hcF : 0 < Cf := lt_of_lt_of_le one_pos hCf1
    have h8 : h / r ≤ (Cf)⁻¹ := by
      rw [div_le_iff₀ hr0, inv_mul_eq_div, le_div_iff₀ hcF]
      exact hr
    have h9 : (h / r) ^ 198 ≤ (Cf)⁻¹ := by
      refine (pow_le_of_le_one (by positivity) ((div_le_one hr0).2 hhr) (by norm_num)).trans h8
    refine (mul_le_mul_of_nonneg_left h9 hKf0).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hcF, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact (le_max_right _ _).trans hC
  have hsum3i : ∀ f : Fin 3 → ℝ, (∀ i, f i ≤ Bw ^ 2 * U) → ∑ i, f i ≤ 3 * (Bw ^ 2 * U) := by
    intro f hf'
    rw [Fin.sum_univ_three]
    linarith only [hf' 0, hf' 1, hf' 2]
  have hk1t : multiIndexAbs k₁ ≤ topq := by omega
  have hk3t : multiIndexAbs k₃ ≤ topq := by omega
  have hA1 := hsum3i _ fun i => hPsiB (Pi.single i q) k₃ (by rw [hsingle]; exact htopq) hk3t
  have hA2 := hsum3i _ fun i => hPsiB k₁ (Pi.single i q) hk1t (by rw [hsingle]; exact htopq)
  have hA3 := hPsiB 0 k₃ (by simp [multiIndexAbs]) hk3t
  have hBc : (cq * Bw) ^ 2 = (h ^ 2) ^ 2 / (10000 * 9 ^ q) := by
    have e : cq * Bw = h ^ 2 / (100 * 3 ^ q) := by
      have : (1 + Cw) ≠ 0 := by linarith
      rw [hcq, hBw]
      unfold mixedCut
      field_simp
    have e9 : (9 : ℝ) ^ q = (3 ^ q) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, div_pow, mul_pow, e9]
    norm_num
  have hmain : cq ^ 2 * (3 * (Bw ^ 2 * U)) + cq ^ 2 * (3 * (Bw ^ 2 * U)) + cq ^ 2 * (Bw ^ 2 * U) =
      7 / 10000 * (h ^ 4 * U / 9 ^ q) := by
    have e : cq ^ 2 * (3 * (Bw ^ 2 * U)) + cq ^ 2 * (3 * (Bw ^ 2 * U)) + cq ^ 2 * (Bw ^ 2 * U) =
        7 * ((cq * Bw) ^ 2 * U) := by ring
    rw [e, hBc]
    ring
  have hfar2 : (cq ^ (2 * q))⁻¹ * Far ≤ 1 / 2 * (h ^ 4 * U / 9 ^ q) := by
    refine hfarfin.trans ((mul_le_mul_of_nonneg_right hKfr (mul_nonneg (by positivity) hU0.le)).trans_eq ?_)
    rw [mul_inv]
    ring
  have hsq : 0 ≤ cq ^ 2 := sq_nonneg _
  have hfin := hcut.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA1 hsq)
    (mul_le_mul_of_nonneg_left hA2 hsq)) (mul_le_mul_of_nonneg_left hA3 hsq)) hfar2)
  rw [hmain] at hfin
  have h8 : 0 ≤ h ^ 4 * U / 9 ^ q := div_nonneg (mul_nonneg (by positivity) hU0.le) (by positivity)
  linarith only [hfin, h8]

end QD.Column
