module

public import QD.Proofs.Inputchange.Lattice
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M2.M2AnchorFactsClaim
public import QD.Lib.RelNorm
public import QD.Lib.ZeroSums
public import QD.Lib.Box
public import QD.Lib.SupDist

/-!
# Proposition 12.3: the box sums (Step 4)

"Use (6.27) at the site or at one endpoint of the bond. The terms with an index outside the box of radius `CJ⁸` have
relative norm after summation at most `Cn^{11}(n+M)^{-N}` ... The rest still has both sums zero and norm at most `2J^{60}` per
box. The boxes clipped to `Λ` have comparable sides and overlap at most `CJ^{24}`. By (6.26) at length `h ≍ J` ..."

`boxes_sum`: a family `Z_i` of site matrices with both sums zero, each localized at a root `o_i`
(`|Z_i(x,y)| ≤ K e^{-κ(|x-o_i| + |y-o_i|)}`), is split by `M2AnchorFactsClaim` (a) into the anchored part on the pairs of the
ball `Q_i` of radius `D` around the root ((6.27), part (b): both sums zero, norm `≤ 2|Q_i|²K`, supported in
`Q_i × Q_i`) and the anchored part on the other pairs (both sums zero, norm `≤ 2|Λ|²Ke^{-κD}`). The first sum is bounded by
(6.26) with the boxes `Q_i` (sides `≤ 2D+1`, overlap `m`); the second by (6.26) with the single box `Λ`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

lemma supDist_le_iff {x y : Fin 3 → ℤ} {D : ℕ} : supDist x y ≤ D ↔ ∀ i, -(D : ℤ) ≤ x i - y i ∧ x i - y i ≤ D := by
  rw [supDist, Finset.sup_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have h1 := h i (Finset.mem_univ i)
    have h2 : ((x i - y i).natAbs : ℤ) ≤ D := by exact_mod_cast h1
    rw [Int.natCast_natAbs] at h2
    exact abs_le.1 h2
  · have h2 : |x i - y i| ≤ D := abs_le.2 (h i)
    rw [← Int.natCast_natAbs] at h2
    exact_mod_cast h2

/-- The ball of radius `D` around a site, clipped to `Λ`, is a box with sides at most `2D + 1`. -/
lemma ball_isBox {n : ℕ} (hΛ : IsCubeOfSide Λ n) (o : Λ) (D : ℕ) :
    IsBoxWithSidesAtMost (2 * D + 1) (Λ.filter fun x => supDist x o.1 ≤ D) := by
  obtain ⟨a, ha⟩ := hΛ
  have hmem : ∀ x, x ∈ Λ ↔ ∀ i, a i + 1 ≤ x i ∧ x i ≤ a i + n := fun x => by
    rw [ha, cube, QD.Lib.Box.mem_box_iff]
  have ho := (hmem o.1).1 o.2
  refine ⟨fun i => max (o.1 i - D) (a i + 1), fun i => min (o.1 i + D) (a i + n), fun i => ?_, ?_, fun i => ?_⟩
  · have := ho i
    simp only
    omega
  · ext x
    rw [Finset.mem_filter, hmem, QD.Lib.Box.mem_box_iff, supDist_le_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      have := h1 i
      have := h2 i
      constructor <;> omega
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h i
        omega
      · have := h i
        omega
  · have := ho i
    have h : boxSide (fun i => max (o.1 i - D) (a i + 1)) (fun i => min (o.1 i + D) (a i + n)) i ≤ 2 * (D : ℤ) + 1 := by
      simp only [boxSide]
      omega
    exact_mod_cast h

/-- The entries of an anchored part vanish outside a set containing the root and the selected pairs. -/
lemma anchoredPart_eq_zero (Z : Matrix Λ Λ ℂ) (o : Λ) (P : Finset (Λ × Λ)) (Q : Finset (Fin 3 → ℤ)) (ho : o.1 ∈ Q)
    (hP : ∀ p ∈ P, p.1.1 ∈ Q ∧ p.2.1 ∈ Q) (x y : Λ) (hxy : x.1 ∉ Q ∨ y.1 ∉ Q) : anchoredPart Z o P x y = 0 := by
  rw [anchoredPart, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply]
  rcases hxy with hx | hy
  · have h1 : x ≠ p.1 := fun h => hx (h ▸ (hP p hp).1)
    have h2 : x ≠ o := fun h => hx (h ▸ ho)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero, zero_mul, smul_zero]
  · have h1 : y ≠ p.2 := fun h => hy (h ▸ (hP p hp).2)
    have h2 : y ≠ o := fun h => hy (h ▸ ho)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero, mul_zero, smul_zero]

lemma anchoredPart_compl (Z : Matrix Λ Λ ℂ) (o : Λ) (P : Finset (Λ × Λ)) :
    anchoredPart Z o Finset.univ = anchoredPart Z o P + anchoredPart Z o Pᶜ := by
  rw [anchoredPart, anchoredPart, anchoredPart, Finset.sum_add_sum_compl]

/-- The cube is a box with sides `n`, of overlap one. -/
lemma cube_isBox {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) : IsBoxWithSidesAtMost n Λ := by
  obtain ⟨a, ha⟩ := hΛ
  refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, ha, fun i => ?_⟩
  · simp only
    omega
  · have h : boxSide (fun i => a i + 1) (fun i => a i + n) i = n := by
      simp only [boxSide]
      ring
    rw [h]
    exact le_refl _

/-- **The box sums.** -/
theorem boxes_sum (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r (1 / 2) →
      ∀ D : ℕ, r ≤ 2 * D + 1 → r ≤ n →
      ∀ (ι : Type) [Fintype ι] (o : ι → Λ) (m : ℕ),
        (∀ x : Fin 3 → ℤ, (Finset.univ.filter fun i => supDist x (o i).1 ≤ D).card ≤ m) →
      ∀ (Z : ι → Matrix Λ Λ ℂ), (∀ i, HasZeroSums (Z i)) →
      ∀ K κ : ℝ, 0 ≤ K → 0 ≤ κ →
        (∀ i x y, ‖Z i x y‖ ≤ K * Real.exp (-(κ * supDist x.1 (o i).1 + κ * supDist y.1 (o i).1))) →
        relNorm ℰ (∑ i, Z i) ≤ ENNReal.ofReal (C * m * ((2 * D + 1) / r) ^ 2 * (2 * ((((2 * D + 1) ^ 3 : ℕ) : ℝ) ^ 2 * K)) +
          C * (n / r) ^ 2 * (Fintype.card ι * (2 * ((Fintype.card Λ : ℝ) ^ 2 * (K * Real.exp (-(κ * D))))))) := by
  obtain ⟨C, hC, hBC⟩ := hB cstar (1 / 2) hc0 hc (by norm_num)
  refine ⟨C, hC, fun n Λ hΛ c hcs hdeg ℰ r hr hfl D hrD hrn ι _ o m hov Z hZ K κ hK hκ hloc => ?_⟩
  classical
  set Q : ι → Finset (Fin 3 → ℤ) := fun i => Λ.filter fun x => supDist x (o i).1 ≤ D
  set ball : ι → Finset Λ := fun i => Finset.univ.filter fun v : Λ => supDist v.1 (o i).1 ≤ D
  set P : ι → Finset (Λ × Λ) := fun i => ball i ×ˢ ball i
  have hmemQ : ∀ i (x : Λ), x.1 ∈ Q i ↔ supDist x.1 (o i).1 ≤ D := fun i x => by
    simp only [Q, Finset.mem_filter, x.2, true_and]
  have hballQ : ∀ i (v : Λ), v ∈ ball i ↔ v.1 ∈ Q i := fun i v => by
    rw [hmemQ]
    simp [ball]
  -- the parts in the balls
  set A : ι → Matrix Λ Λ ℂ := fun i => anchoredPart (Z i) (o i) (P i)
  set B : ι → Matrix Λ Λ ℂ := fun i => anchoredPart (Z i) (o i) (P i)ᶜ
  have hsplit : ∑ i, Z i = ∑ i, A i + ∑ i, B i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← anchoredPart_compl, ((hA n Λ hΛ (Z i) (o i)).1 (hZ i))]
  have hcardball : ∀ i, ((ball i).card : ℝ) ≤ (((2 * D + 1) ^ 3 : ℕ) : ℝ) := fun i => by
    have h := card_ball_le (Λ := Λ) (o i).1 D
    have e : ball i = Finset.univ.filter fun v : Λ => supDist (o i).1 v.1 ≤ D := by
      simp only [ball, QD.Lib.SupDist.supDist_comm]
    rw [e]
    exact_mod_cast h
  have hAn : ∀ i, matOpNorm (A i) ≤ 2 * ((((2 * D + 1) ^ 3 : ℕ) : ℝ) ^ 2 * K) := fun i => by
    refine ((hA n Λ hΛ (Z i) (o i)).2.1 (P i)).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc ∑ p ∈ P i, ‖Z i p.1 p.2‖ ≤ ∑ _p ∈ P i, K := Finset.sum_le_sum fun p _ =>
          (hloc i p.1 p.2).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by
            have := mul_nonneg hκ (Nat.cast_nonneg (supDist p.1.1 (o i).1))
            have := mul_nonneg hκ (Nat.cast_nonneg (supDist p.2.1 (o i).1))
            linarith)))
      _ = ((ball i).card : ℝ) ^ 2 * K := by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hcardball i) 2) hK
  have hBn : ∀ i, matOpNorm (B i) ≤ 2 * ((Fintype.card Λ : ℝ) ^ 2 * (K * Real.exp (-(κ * D)))) := fun i => by
    refine ((hA n Λ hΛ (Z i) (o i)).2.1 (P i)ᶜ).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc ∑ p ∈ (P i)ᶜ, ‖Z i p.1 p.2‖ ≤ ∑ _p : Λ × Λ, K * Real.exp (-(κ * D)) := by
          refine (Finset.sum_le_sum fun p hp => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
          refine (hloc i p.1 p.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
          have hp' : ¬ (p.1 ∈ ball i ∧ p.2 ∈ ball i) := by
            rw [Finset.mem_compl, Finset.mem_product] at hp
            exact hp
          have h1 := mul_nonneg hκ (Nat.cast_nonneg (supDist p.1.1 (o i).1))
          have h2 := mul_nonneg hκ (Nat.cast_nonneg (supDist p.2.1 (o i).1))
          rcases not_and_or.1 hp' with h | h
          · have : (D : ℝ) ≤ supDist p.1.1 (o i).1 := by
              have : ¬ supDist p.1.1 (o i).1 ≤ D := by simpa [ball] using h
              exact_mod_cast (Nat.lt_of_not_le this).le
            nlinarith
          · have : (D : ℝ) ≤ supDist p.2.1 (o i).1 := by
              have : ¬ supDist p.2.1 (o i).1 ≤ D := by simpa [ball] using h
              exact_mod_cast (Nat.lt_of_not_le this).le
            nlinarith
      _ = (Fintype.card Λ : ℝ) ^ 2 * (K * Real.exp (-(κ * D))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast
          ring
  -- the boxes around the roots
  have hQbox : ∀ i, IsBoxWithSidesAtMost (2 * D + 1 : ℝ) (Q i) ∧ Q i ⊆ Λ := fun i => by
    refine ⟨?_, Finset.filter_subset _ _⟩
    have := ball_isBox hΛ (o i) D
    exact_mod_cast this
  have hQov : HasOverlapAtMost m Q := fun x => by
    refine le_trans (Finset.card_le_card fun i hi => ?_) (hov x)
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    exact (Finset.mem_filter.1 hi.2).2
  have h1 := (hBC n Λ hΛ c hcs hdeg ℰ r hr hfl (2 * D + 1) hrD m ι Q hQbox hQov).2 A
    (fun i x y hxy => anchoredPart_eq_zero (Z i) (o i) (P i) (Q i)
      ((hmemQ i (o i)).2 (by rw [QD.Lib.Walk.supDist_self]; exact Nat.zero_le _))
      (fun p hp => by
        rw [Finset.mem_product] at hp
        exact ⟨(hballQ i p.1).1 hp.1, (hballQ i p.2).1 hp.2⟩) x y hxy)
    (fun i => ((hA n Λ hΛ (Z i) (o i)).2.1 (P i)).1)
  -- the single box `Λ`
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le hr hrn
    exact_mod_cast this
  have hΛov : HasOverlapAtMost 1 (fun _ : Unit => Λ) := fun x => by
    refine (Finset.card_le_univ _).trans ?_
    simp
  have h2 := (hBC n Λ hΛ c hcs hdeg ℰ r hr hfl n hrn 1 Unit (fun _ => Λ)
    (fun _ => ⟨by exact_mod_cast cube_isBox hΛ hn1, subset_rfl⟩) hΛov).2 (fun _ => ∑ i, B i)
    (fun _ x y hxy => hxy.elim (fun h => absurd x.2 h) (fun h => absurd y.2 h))
    (fun _ => QD.Lib.ZeroSums.hasZeroSums_sum _ _ fun i _ => ((hA n Λ hΛ (Z i) (o i)).2.1 (P i)ᶜ).1)
  rw [Fintype.sum_unique, ciSup_const, Nat.cast_one, mul_one] at h2
  rw [hsplit]
  refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (h1.trans (ENNReal.ofReal_le_ofReal ?_)) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine mul_le_mul_of_nonneg_left (Real.iSup_le hAn (by positivity)) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change ‖∑ i, B i‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖B i‖ ≤ ∑ _i : ι, 2 * ((Fintype.card Λ : ℝ) ^ 2 * (K * Real.exp (-(κ * D)))) :=
          Finset.sum_le_sum fun i _ => hBn i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QD.Inputchange
