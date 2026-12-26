module

public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2GapClaim
public import QD.Statements.Background.ItoFormula
public import QD.Lib.MatrixNorms
public import QD.Lib.Semicircle
public import QD.Lib.PersistShared

/-!
# Proof of `QD.M4InputsClaim.Stmt` (`M4InputsClaim`)

§8.3: the column bound is (5.12) (Lemma 5.5, signs `+,-`), the number of directions is a
count of the sites, site pairs and bonds, (6.17) is `M2GapClaim`, and the block facts come from the nearest-neighbour support of
the directions.
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace QD.M4InputsClaim

open QD.Lib.PersistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M n : ℕ}

/-- The diagonal directions and the two kinds of strictly upper directions fit into the entries of the site blocks. -/
lemma card_site_le :
    Fintype.card (Λ × Fin M) + Fintype.card (SiteOffIndex Λ M × Bool) ≤ Fintype.card (Λ × Fin M × Fin M) := by
  rw [← Fintype.card_sum]
  refine Fintype.card_le_of_injective
    (Sum.elim (fun p => (p.1, p.2, p.2))
      (fun q => if q.2 then (q.1.1.1, q.1.1.2.2, q.1.1.2.1) else q.1.1)) ?_
  rintro (⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, h⟩, r⟩) (⟨x', a'⟩ | ⟨⟨⟨x', a', b'⟩, h'⟩, r'⟩) e
  · simp only [Sum.elim_inl, Prod.mk.injEq] at e
    rw [e.1, e.2.1]
  · exfalso
    dsimp only at h'
    cases r' <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at e
    · exact h'.ne (e.2.1.symm.trans e.2.2)
    · exact h'.ne (e.2.2.symm.trans e.2.1)
  · exfalso
    dsimp only at h
    cases r <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at e
    · exact h.ne (e.2.1.trans e.2.2.symm)
    · exact h.ne (e.2.2.trans e.2.1.symm)
  · dsimp only at h h'
    cases r <;> cases r' <;>
      simp only [Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    · have hlt : b < a := by
        rw [e.2.2, e.2.1]
        exact h'
      exact absurd hlt (lt_asymm h)
    · have hlt : b < a := by
        rw [e.2.1, e.2.2]
        exact h'
      exact absurd hlt (lt_asymm h)
    · obtain ⟨rfl, rfl, rfl⟩ := e
      rfl

lemma card_direction_le (hΛ : IsCubeOfSide Λ n) :
    (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 7 * (n : ℝ) ^ 3 * (M : ℝ) ^ 2 := by
  have hc : Fintype.card Λ = n ^ 3 := by rw [Fintype.card_coe, card_cube hΛ]
  have hs := card_site_le (Λ := Λ) (M := M)
  have hb : Fintype.card (BondIndex Λ) ≤ n ^ 3 * 3 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, hc, Fintype.card_fin]
  have hs' : Fintype.card (Λ × Fin M × Fin M) = n ^ 3 * (M * M) := by
    rw [Fintype.card_prod, Fintype.card_prod, hc, Fintype.card_fin]
  have hbb : Fintype.card (BondIndex Λ × Fin M × Fin M × Bool) ≤ n ^ 3 * 3 * (M * (M * 2)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ hb
  have h : Fintype.card (CubeDirection Λ M) ≤ 7 * n ^ 3 * M ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_sum, ← add_assoc]
    refine (Nat.add_le_add (hs.trans_eq hs') hbb).trans_eq ?_
    ring
  exact_mod_cast h

/-- In a nonzero displacement the site blocks vanish. -/
lemma block_orbDisplace_self (k : Fin 3 → ℕ) (hk : 0 < multiIndexAbs k)
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : block (orbDisplace k V) x x = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hk)
  have h : displacementMonomial k (x.1 - x.1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [sub_self, Pi.zero_apply, zero_pow hi]
  funext a b
  simp only [block, orbDisplace, h, Int.cast_zero, zero_mul, Matrix.zero_apply]

lemma abs_displacementMonomial_le_one (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) (hd : ∀ i, |d i| ≤ 1) :
    |(displacementMonomial k d : ℝ)| ≤ 1 := by
  have h : |displacementMonomial k d| ≤ 1 := by
    rw [displacementMonomial, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hd i)
  exact_mod_cast h

/-- A nonzero bond block of a modified direction joins nearest neighbours. -/
lemma abs_monomial_le_of_block_ne (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) (k : Fin 3 → ℕ) (hk : 0 < multiIndexAbs k) (x y : Λ)
    (h : block (modDirection S s G (direction S ι)) x y ≠ 0) :
    |(displacementMonomial k (x.1 - y.1) : ℝ)| ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hk)
    have h0 : displacementMonomial k (x.1 - x.1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [sub_self, Pi.zero_apply, zero_pow hi]
    rw [h0, Int.cast_zero, abs_zero]
    exact zero_le_one
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  have hne : (x, a) ≠ (y, b) := fun e => hxy (Prod.ext_iff.1 e).1
  have hV : direction S ι (x, a) (y, b) ≠ 0 := by
    intro h0
    apply hb
    simp only [block, modDirection, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne,
      smul_zero, sub_zero, h0, Matrix.zero_apply]
  have hsup := QD.Lib.MatrixNorms.direction_support S ι _ _ hV
  refine abs_displacementMonomial_le_one k _ fun i => ?_
  have hcoord : ∀ j : Fin 3, |coordVec j i| ≤ 1 := fun j => by
    rw [coordVec, Pi.single_apply]
    split <;> simp
  revert hsup
  cases ι.root with
  | inl r =>
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) hxy
  | inr bd =>
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only at h1 h2 <;> rw [h1, h2]
    · simp only [BondIndex.upper, Pi.sub_apply, Pi.add_apply, sub_add_cancel_left, abs_neg]
      exact hcoord _
    · simp only [BondIndex.upper, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
      exact hcoord _

/-- (5.12) for `K⁺_s`, from Lemma 5.5 with the signs `+, -`. -/
lemma column_bound (hwalk : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
        let S := walkMatrix c Λ
        let z : ℂ := ⟨E, η⟩
        let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
        let h := heightLength (1 - s) η
        h ≤ n → ∀ y : Λ, √(∑ x, ‖walkKernel S s m (starRingEnd ℂ m) x y‖ ^ 2) ≤ C * √h ∧
          √(∑ x, ‖walkKernel S s m (starRingEnd ℂ m) y x‖ ^ 2) ≤ C * √h := by
  obtain ⟨C, c', hC, -, Cm, H⟩ := hwalk cstar hc0 hc1 a b ha hab hb 1 le_rfl 1 one_pos
  refine ⟨C, hC, fun n Λ hΛ cf hcf hdeg s hs0 hs1 E η hE hη0 hη1 hpos => ?_⟩
  intro S z m h hn y
  have hn1 : 1 ≤ n := by
    have := Finset.card_pos.2 ⟨_, y.2⟩
    rw [card_cube hΛ] at this
    exact Nat.one_le_iff_ne_zero.2 fun h0 => by simp [h0] at this
  obtain ⟨a₀, hΛ'⟩ := hΛ
  have hlohi : (fun i => a₀ i + 1) ≤ (fun i => a₀ i + (n : ℤ)) := fun i => by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    dsimp only
    omega
  have hside : ∀ i, boxSide (fun i => a₀ i + 1) (fun i => a₀ i + (n : ℤ)) i = n := fun i => by
    unfold boxSide
    dsimp only
    omega
  have H1 := (H Λ _ _ n hlohi hΛ' (fun i => (hside i).le)
    (fun i => by rw [hside i, one_mul, Int.cast_natCast]) cf hcf hdeg).2.2.2.2
  have H2 := H1 E E η hE hE hη0 hη1 true false s hs0 hs1 hpos
  simp only [ite_true, Bool.false_eq_true, ite_false] at H2
  have hm2 : (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) = conj m := by
    have hz : (⟨E, -η⟩ : ℂ) = conj z := Complex.ext rfl rfl
    simp only [m]
    split
    · rw [hz, QD.Lib.Semicircle.scStieltjes_conj]
    · rfl
  rw [hm2] at H2
  have H3 := (H2 (by rw [one_mul]; exact hn)).2.2.1 y y
  exact ⟨le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) H3,
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) H3⟩

/-- Proof of the text claim `M4InputsClaim`. -/
theorem proof : QD.M1Walk.Stmt → QD.M2GapClaim.Stmt → QD.ItoFormula.Stmt → QD.M4InputsClaim.Stmt := by
  intro hwalk hgap _ cstar hc0 hc1 a b ha hab hb
  obtain ⟨C, hC, Hcol⟩ := column_bound hwalk hc0 hc1 ha hab hb
  obtain ⟨C₀, ε₂₀, hC₀, hε, Hgap⟩ := hgap a b ha hab hb
  refine ⟨C, C₀, ε₂₀, hC, hC₀, hε, fun n Λ hΛ c hc hdeg M hM s hs0 hs1 E η hE hη0 hη1 hpos => ?_⟩
  intro S z m h
  refine ⟨Hcol n Λ hΛ c hc hdeg s hs0 hs1 E η hE hη0 hη1 hpos, card_direction_le hΛ, ?_⟩
  intro H' g _ _ G ε₂ _ hε₂ hX hXX
  have hgap' := Hgap cstar hc0 hc1 n Λ hΛ c hc hdeg M hM s z G hs0 hs1 hE hη0 hη1 hpos hX
    (hXX.trans (mul_le_mul_of_nonneg_right hε₂ (sq_nonneg _)))
  refine ⟨hgap'.1, hgap'.2, fun ι k hk => ?_⟩
  intro V
  exact ⟨fun x => block_orbDisplace_self k hk V x, fun x y hxy => abs_monomial_le_of_block_ne S s G ι k hk x y hxy⟩

end QD.M4InputsClaim
