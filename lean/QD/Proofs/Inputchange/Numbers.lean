module

public import QD.Proofs.Inputchange.Telescope

/-!
# Proposition 12.3: the overlap of the boxes around the roots and the numbers of the box sums (proof of Proposition 12.3)

"Summing the boxes around the sites and bonds with (6.26), whose overlap is `C J^{24}`": the bonds whose root lies
within `D` of a point `x` number at most `(2D+1)³(2D+3)³` (`overlap_le`), and with `D = ⌈J^{11}⌉`, `r = J` the right side of
`boxes_sum` is at most `10⁷ C J^{152} K` (`sum_numbers`): the boxes give `2·3^{14} J^{152}`, and the remainder, with the volume
factors `|Λ|^6 ≤ e^{18J}`, is killed by `e^{-κD} ≤ e^{-J²/2}`.
-/

public section

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The overlap of the boxes around the roots.** -/
lemma overlap_le (x : Fin 3 → ℤ) (D : ℕ) :
    (Finset.univ.filter fun i : Fin (bondList Λ).length => supDist x ((bondList Λ)[i]).1.1 ≤ D).card ≤
      (2 * D + 1) ^ 3 * (2 * (D + 1) + 1) ^ 3 := by
  classical
  set B : ℕ → Finset Λ := fun R => Finset.univ.filter fun v : Λ => supDist x v.1 ≤ R
  have hmaps : ∀ i ∈ (Finset.univ.filter fun i : Fin (bondList Λ).length => supDist x ((bondList Λ)[i]).1.1 ≤ D),
      (bondList Λ)[i] ∈ B D ×ˢ B (D + 1) := by
    intro i hi
    have hD := (Finset.mem_filter.1 hi).2
    have h1 : supDist ((bondList Λ)[i]).2.1 ((bondList Λ)[i]).1.1 ≤ 1 :=
      supDist_le_one_of_mem_bondList (List.getElem_mem (l := bondList Λ) i.2)
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hD⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have htri := QD.Lib.Walk.supDist_triangle x ((bondList Λ)[i]).1.1 ((bondList Λ)[i]).2.1
    rw [QD.Lib.SupDist.supDist_comm ((bondList Λ)[i]).1.1] at htri
    omega
  have hinj : Set.InjOn (fun i : Fin (bondList Λ).length => (bondList Λ)[i])
      (Finset.univ.filter fun i : Fin (bondList Λ).length => supDist x ((bondList Λ)[i]).1.1 ≤ D) := by
    intro i _ j _ hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff nodup_bondList).1 hij)
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (card_ball_le x D) (card_ball_le x (D + 1))

/-- `D = ⌈J^{11}⌉` lies between `J^{11}` and `J^{11} + 1`. -/
lemma ceil_bounds {J : ℝ} (hJ : 0 ≤ J) : J ^ 11 ≤ (⌈J ^ 11⌉₊ : ℝ) ∧ (⌈J ^ 11⌉₊ : ℝ) ≤ J ^ 11 + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (pow_nonneg hJ 11)).le⟩

/-- **The numbers of the box sums.** -/
lemma sum_numbers {C J K cardΛ : ℝ} {n N : ℕ} (hC : 0 ≤ C) (hJ : 8000 ≤ J) (hK : 0 ≤ K) (hn : (n : ℝ) ≤ cardΛ)
    (hcard : cardΛ ≤ Real.exp (3 * J)) (hN : (N : ℝ) ≤ cardΛ ^ 2) :
    C * (((2 * ⌈J ^ 11⌉₊ + 1) ^ 3 * (2 * (⌈J ^ 11⌉₊ + 1) + 1) ^ 3 : ℕ) : ℝ) * ((2 * ⌈J ^ 11⌉₊ + 1) / J) ^ 2 *
        (2 * ((((2 * ⌈J ^ 11⌉₊ + 1) ^ 3 : ℕ) : ℝ) ^ 2 * K)) +
      C * (n / J) ^ 2 * (N * (2 * (cardΛ ^ 2 * (K * Real.exp (-((J ^ 9)⁻¹ / 2 * ⌈J ^ 11⌉₊)))))) ≤
      C * (10 ^ 7 * J ^ 152) * K := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨hD1, hD2⟩ := ceil_bounds hJ0.le
  set D : ℝ := (⌈J ^ 11⌉₊ : ℝ) with hDdef
  have hJ11 : 5 ≤ J ^ 11 := le_trans (by linarith) (le_self_pow₀ hJ1 (by norm_num))
  have hd : 2 * D + 1 ≤ 3 * J ^ 11 := by linarith
  have hd' : 2 * (D + 1) + 1 ≤ 3 * J ^ 11 := by linarith
  have hD0 : 0 ≤ D := by positivity
  -- the boxes
  have t1 : C * (((2 * ⌈J ^ 11⌉₊ + 1) ^ 3 * (2 * (⌈J ^ 11⌉₊ + 1) + 1) ^ 3 : ℕ) : ℝ) * ((2 * ⌈J ^ 11⌉₊ + 1) / J) ^ 2 *
      (2 * ((((2 * ⌈J ^ 11⌉₊ + 1) ^ 3 : ℕ) : ℝ) ^ 2 * K)) ≤ C * (2 * 3 ^ 14 * J ^ 152) * K := by
    push_cast
    rw [← hDdef]
    have a : (2 * D + 1) ^ 11 * (2 * (D + 1) + 1) ^ 3 ≤ (3 * J ^ 11) ^ 11 * (3 * J ^ 11) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hd 11) (pow_le_pow_left₀ (by positivity) hd' 3)
        (by positivity) (by positivity)
    have e : C * ((2 * D + 1) ^ 3 * (2 * (D + 1) + 1) ^ 3) * ((2 * D + 1) / J) ^ 2 * (2 * (((2 * D + 1) ^ 3) ^ 2 * K)) =
        2 * C * K * ((2 * D + 1) ^ 11 * (2 * (D + 1) + 1) ^ 3) / J ^ 2 := by
      field_simp
    have e' : C * (2 * 3 ^ 14 * J ^ 152) * K = 2 * C * K * ((3 * J ^ 11) ^ 11 * (3 * J ^ 11) ^ 3) / J ^ 2 := by
      field_simp
    rw [e, e']
    gcongr
  -- the remainder
  have t2 : C * (n / J) ^ 2 * (N * (2 * (cardΛ ^ 2 * (K * Real.exp (-((J ^ 9)⁻¹ / 2 * ⌈J ^ 11⌉₊)))))) ≤ 2 * C * K := by
    have hc0 : 0 ≤ cardΛ := le_trans (Nat.cast_nonneg n) hn
    have hnJ : (n / J) ^ 2 ≤ cardΛ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ((div_le_self (Nat.cast_nonneg n) hJ1).trans hn) 2
    have hκD : J ^ 2 / 2 ≤ (J ^ 9)⁻¹ / 2 * D := by
      have h : J ^ 2 = (J ^ 9)⁻¹ * J ^ 11 := by field_simp
      rw [h]
      have := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ (J ^ 9)⁻¹)
      linarith
    have hexp : cardΛ ^ 6 * Real.exp (-((J ^ 9)⁻¹ / 2 * D)) ≤ 1 := by
      have h6 : cardΛ ^ 6 ≤ Real.exp (18 * J) := by
        calc cardΛ ^ 6 ≤ Real.exp (3 * J) ^ 6 := pow_le_pow_left₀ hc0 hcard 6
          _ = Real.exp (18 * J) := by rw [← Real.exp_nat_mul]; ring_nf
      calc cardΛ ^ 6 * Real.exp (-((J ^ 9)⁻¹ / 2 * D)) ≤ Real.exp (18 * J) * Real.exp (-(J ^ 2 / 2)) :=
            mul_le_mul h6 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (18 * J - J ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc C * (n / J) ^ 2 * (N * (2 * (cardΛ ^ 2 * (K * Real.exp (-((J ^ 9)⁻¹ / 2 * ⌈J ^ 11⌉₊)))))) ≤
          C * cardΛ ^ 2 * (cardΛ ^ 2 * (2 * (cardΛ ^ 2 * (K * Real.exp (-((J ^ 9)⁻¹ / 2 * D)))))) := by
          rw [← hDdef]
          gcongr
      _ = 2 * C * K * (cardΛ ^ 6 * Real.exp (-((J ^ 9)⁻¹ / 2 * D))) := by ring
      _ ≤ 2 * C * K * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * C * K := mul_one _
  have hJ152 : 1 ≤ J ^ 152 := one_le_pow₀ hJ1
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have : 2 * C * K ≤ C * K * (434062 * J ^ 152) := by nlinarith
  have e3 : C * (10 ^ 7 * J ^ 152) * K = C * (2 * 3 ^ 14 * J ^ 152) * K + C * K * (434062 * J ^ 152) := by ring
  rw [e3]
  linarith

end QD.Inputchange
