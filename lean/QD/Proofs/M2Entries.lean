module

public import QD.Statements.M2.M2Entries
public import QD.Statements.M2.M2Localization
public import QD.Statements.M2.M2AnchorFactsClaim
public import QD.Statements.M2.M2FloorClaim
public import QD.Statements.M1.EnergyFormClaim
public import QD.Lib.Transforms
public import QD.Lib.ZeroSums

/-!
# Proof of Corollary 6.11 (Localization with small entries)

The anchored parts are bounded by their entries. The relative norm of `∑ T_U` (the first bound of
(5.31)) is read off Proposition 6.10 for the one-element family with `U₁ = U₂ = Λ`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal

namespace QD.M2Entries

open QD.Lib.ZeroSums

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The operator norm is subadditive over finite sums. -/
lemma matOpNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix σ σ ℂ) :
    matOpNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, matOpNorm (A i) := by
  unfold matOpNorm
  rw [map_sum]
  exact norm_sum_le _ _

/-- The first bound of (5.31) for a matrix with zero sums, from Proposition 6.10. -/
lemma relNorm_le_of_zeroSums (hloc : QD.M2Localization.Stmt) (hfloor : QD.M2FloorClaim.Stmt) (cstar : ℝ)
    (h0 : 0 < cstar) (h1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → Λ.Nonempty →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ τ a : ℝ, 0 < τ → 0 ≤ a → ∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z →
      relNorm (energyForm (walkMatrix c Λ) τ a) Z ≤ ENNReal.ofReal (C * (1 + τ * n ^ 2) * matOpNorm Z) := by
  obtain ⟨C, hC, H⟩ := hloc cstar (1 / 2) h0 h1 (by norm_num)
  refine ⟨C, hC, fun n Λ hΛ hne c hc hdeg τ a hτ ha Z hZ => ?_⟩
  obtain ⟨o, ho⟩ := hne
  have hbox : IsBoxWithSidesAtMost (n : ℝ) Λ := by
    obtain ⟨b, hb⟩ := hΛ
    have ho' := ho
    rw [hb] at ho'
    unfold cube box at ho'
    rw [Finset.mem_Icc] at ho'
    refine ⟨fun i => b i + 1, fun i => b i + n, le_trans ho'.1 ho'.2, hb, fun i => ?_⟩
    have : boxSide (fun i => b i + 1) (fun i => b i + (n : ℤ)) i = (n : ℤ) := by
      unfold boxSide
      ring
    rw [this]
    simp
  have hn : (0 : ℝ) < n := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hΛ
      rw [hb] at ho
      unfold cube box at ho
      rw [Finset.mem_Icc] at ho
      have h2 := le_trans (ho.1 0) (ho.2 0)
      simp at h2
    exact_mod_cast Nat.pos_of_ne_zero hn0
  set r : ℝ := min (n : ℝ) (τ ^ (-(1 / 2 : ℝ))) with hr
  have hτr : (0 : ℝ) < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have hr0 : 0 < r := lt_min hn hτr
  have hfl := (hfloor cstar h0 h1 n Λ hΛ c hc hdeg).2 τ a r hτ ha hr0 (min_le_right _ _)
  have hov : HasOverlapAtMost 1 (fun _ : Unit => Λ) := fun x =>
    (Finset.card_filter_le _ _).trans (by simp)
  have key := H n Λ hΛ c hc hdeg _ r hr0 hfl Unit (fun _ => Z) (fun _ => hZ) (fun _ => Λ) (fun _ => Λ)
    (fun _ => ⟨o, ho⟩) n n 1 1 (fun _ => ⟨subset_rfl, ho⟩) (fun _ => ⟨hbox, hbox⟩) hov hov (min_le_left _ _) le_rfl
  dsimp only at key
  obtain ⟨key, hB⟩ := key
  have hB0 := hB () rfl
  have hT : (Finset.univ.filter fun p : Λ × Λ => ¬(p.1.1 ∈ Λ ∧ p.2.1 ∈ Λ)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun p _ h => h ⟨p.1.2, p.2.2⟩
  have hT0 : anchoredPart Z (⟨o, ho⟩ : Λ) (∅ : Finset (Λ × Λ)) = 0 := by
    simp [anchoredPart]
  have hN : matOpNorm (0 : Matrix Λ Λ ℂ) = 0 := by
    simp [matOpNorm]
  simp only [hB0, hT, hT0, add_zero, ciSup_const, Finset.univ_unique, Finset.sum_singleton,
    QD.Lib.Transforms.relNorm_zero, hN, mul_zero, ENNReal.ofReal_zero, Nat.cast_one, mul_one] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : ((n : ℝ) / r) ^ 2 ≤ 1 + τ * n ^ 2 := by
    have hτn : 0 ≤ τ * (n : ℝ) ^ 2 := by positivity
    rcases min_choice (n : ℝ) (τ ^ (-(1 / 2 : ℝ))) with h | h
    · rw [hr, h, div_self hn.ne']
      linarith
    · have h2 : (τ ^ (-(1 / 2 : ℝ))) ^ 2 = τ⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
        norm_num [Real.rpow_neg_one]
      rw [hr, h, div_pow, h2, div_inv_eq_mul]
      linarith
  have hZ0 : 0 ≤ matOpNorm Z := norm_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC.le) hZ0

theorem proof : QD.M2Localization.Stmt → QD.M2AnchorFactsClaim.Stmt → QD.M2FloorClaim.Stmt → QD.EnergyFormClaim.Stmt →
    QD.M2Entries.Stmt := by
  intro hloc hanchor hfloor _ cstar c₁ h0 h1 hc₁
  obtain ⟨C₁, hC₁, H⟩ := hloc cstar c₁ h0 h1 hc₁
  obtain ⟨C₂, hC₂, HZ⟩ := relNorm_le_of_zeroSums hloc hfloor cstar h0 h1
  refine ⟨2 * C₁ + 2 * C₂, by positivity, ?_⟩
  intro n Λ hΛ c hc hdeg τ a r hτ _ ha hr hfl ι _ Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hov₁ hov₂ hrn hn β₁ β₂
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Finset.univ_eq_empty, Finset.sum_empty, QD.Lib.Transforms.relNorm_zero]
    exact zero_le
  obtain ⟨i₀⟩ := id hι
  have hne : Λ.Nonempty := ⟨(o i₀).1, (o i₀).2⟩
  have key := (H n Λ hΛ c hc hdeg _ r hr hfl ι Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hov₁ hov₂ hrn hn).1
  set PB : ι → Finset (Λ × Λ) := fun i => Finset.univ.filter fun p : Λ × Λ =>
    (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i) with hPB
  set PT : ι → Finset (Λ × Λ) := fun i => Finset.univ.filter fun p : Λ × Λ =>
    ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) with hPT
  set SB : ι → ℝ := fun i => ∑ p ∈ PB i, ‖Y i p.1 p.2‖ with hSB
  set ST : ι → ℝ := fun i => ∑ p ∈ PT i, ‖Y i p.1 p.2‖ with hST
  have hβ₁ : β₁ = ⨆ i, SB i := rfl
  have hβ₂ : β₂ = ∑ i, ST i := rfl
  have hSBle : ∀ i, SB i ≤ β₁ := fun i => hβ₁ ▸ le_ciSup (Set.finite_range SB).bddAbove i
  have hSB0 : ∀ i, 0 ≤ SB i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hST0 : ∀ i, 0 ≤ ST i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSTle : ∀ i, ST i ≤ β₂ := fun i => hβ₂ ▸ Finset.single_le_sum (fun j _ => hST0 j) (Finset.mem_univ i)
  have hb₁ : 0 ≤ β₁ := (hSB0 i₀).trans (hSBle i₀)
  have hb₂ : 0 ≤ β₂ := (hST0 i₀).trans (hSTle i₀)
  set M : ℝ := ⨆ i, matOpNorm (Y i) with hM
  have hMle : ∀ i, matOpNorm (Y i) ≤ M := fun i => le_ciSup (Set.finite_range fun i => matOpNorm (Y i)).bddAbove i
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hMle i₀)
  have hA := fun i P => ((hanchor n Λ hΛ (Y i) (o i)).2.1 P)
  have hBn : ∀ i, matOpNorm (anchoredPart (Y i) (o i) (PB i)) ≤ 2 * β₁ := fun i =>
    (hA i (PB i)).2.trans (mul_le_mul_of_nonneg_left (hSBle i) (by norm_num))
  have hBT : ∀ i, matOpNorm (anchoredPart (Y i) (o i) (PB i) + anchoredPart (Y i) (o i) (PT i)) ≤
      2 * (β₁ + β₂) := by
    intro i
    have hd : Disjoint (PB i) (PT i) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [hPB, hPT, Finset.mem_filter] at hp hq
      exact hq.2 hp.2.1
    have hu : anchoredPart (Y i) (o i) (PB i) + anchoredPart (Y i) (o i) (PT i) =
        anchoredPart (Y i) (o i) (PB i ∪ PT i) := by
      unfold anchoredPart
      rw [Finset.sum_union hd]
    rw [hu]
    refine (hA i _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Finset.sum_union hd]
    exact add_le_add (hSBle i) (hSTle i)
  have hTsum : matOpNorm (∑ i, anchoredPart (Y i) (o i) (PT i)) ≤ 2 * β₂ := by
    refine (matOpNorm_sum_le _ _).trans ?_
    rw [hβ₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hA i (PT i)).2
  have hTrel := HZ n Λ hΛ hne c hc hdeg τ a hτ ha _
    (hasZeroSums_sum Finset.univ (fun i => anchoredPart (Y i) (o i) (PT i)) fun i _ => (hA i (PT i)).1)
  have hsup₁ : (⨆ i, (matOpNorm (Y i) + matOpNorm (anchoredPart (Y i) (o i) (PB i) +
      anchoredPart (Y i) (o i) (PT i)))) ≤ M + 2 * (β₁ + β₂) :=
    ciSup_le fun i => add_le_add (hMle i) (hBT i)
  have hsup₂ : (⨆ i, matOpNorm (anchoredPart (Y i) (o i) (PB i))) ≤ 2 * β₁ := ciSup_le hBn
  have hk₁ : 0 ≤ C₁ * m₁ * (n₁ / r) ^ 2 := by positivity
  have hk₂ : 0 ≤ C₁ * m₂ * (n₂ / r) ^ 2 := by positivity
  have hX : 0 ≤ C₁ * m₁ * (n₁ / r) ^ 2 * (M + 2 * (β₁ + β₂)) := mul_nonneg hk₁ (by linarith)
  have hW : 0 ≤ C₁ * m₂ * (n₂ / r) ^ 2 * (2 * β₁) := mul_nonneg hk₂ (by linarith)
  have hV : 0 ≤ C₂ * (1 + τ * n ^ 2) * (2 * β₂) := mul_nonneg (by positivity) (by linarith)
  refine key.trans ?_
  refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsup₁ hk₁))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsup₂ hk₂)))
    (hTrel.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hTsum (by positivity))))).trans ?_
  rw [← ENNReal.ofReal_add hX hW, ← ENNReal.ofReal_add (add_nonneg hX hW) hV]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : 0 ≤ (m₁ : ℝ) * (n₁ / r) ^ 2 := by positivity
  have e₂ : 0 ≤ (m₂ : ℝ) * (n₂ / r) ^ 2 := by positivity
  have e₃ : (0 : ℝ) ≤ 1 + τ * n ^ 2 := by positivity
  have p₁ : 0 ≤ (m₁ : ℝ) * (n₁ / r) ^ 2 * (C₁ * M + C₂ * (2 * M + 2 * β₁ + 2 * β₂)) :=
    mul_nonneg e₁ (add_nonneg (mul_nonneg hC₁.le hM0) (mul_nonneg hC₂.le (by linarith)))
  have p₂ : 0 ≤ (m₂ : ℝ) * (n₂ / r) ^ 2 * β₁ * (2 * C₂) :=
    mul_nonneg (mul_nonneg e₂ hb₁) (by linarith)
  have p₃ : 0 ≤ (1 + τ * n ^ 2) * β₂ * (2 * C₁) :=
    mul_nonneg (mul_nonneg e₃ hb₂) (by linarith)
  linear_combination p₁ + p₂ + p₃

end QD.M2Entries
