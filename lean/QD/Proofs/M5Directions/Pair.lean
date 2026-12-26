module

public import QD.Proofs.M5Directions.Net
public import QD.Proofs.M5Directions.Geom

/-!
# (9.6): Steps 1-3 for an off-diagonal block

proof of Proposition 9.2. On the triples of `Ω_x` and `Ω_y`, a triple in the star of each site (Lemma 9.10
supplies their counts), the off-diagonal test with nets (`block_bound`) bounds `‖𝒴_{xy}‖ ≤ e^{500b}` outside an event of
probability `exp(19M - Mb)`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M5Directions

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] in
lemma decouple_empty (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) : decouple H (orbitalsOf M (∅ : Finset σ)) = H := by
  ext a b
  simp [decouple_apply, orbitalsOf]

omit [Fintype σ] [DecidableEq σ] in
/-- The variance of the block law in the star of a site. -/
lemma var_star {G : SimpleGraph σ} {cg Cg : ℝ} (hcg : 0 < cg) (v : σ → σ → ℝ) (hsym : ∀ x y, v x y = v y x)
    (hdiag : ∀ x, cg / M ≤ v x x ∧ v x x ≤ Cg / M) (hadj : ∀ x y, G.Adj x y → cg / M ≤ v x y ∧ v x y ≤ Cg / M)
    {w y : σ} (h : w = y ∨ G.Adj y w) : cg / M ≤ √(v w y) ^ 2 := by
  have hv : cg / M ≤ v w y := by
    rcases h with rfl | h
    · exact (hdiag w).1
    · rw [hsym]; exact (hadj y w h).1
  have h0 : 0 ≤ cg / M := by positivity
  rw [Real.sq_sqrt (h0.trans hv)]
  exact hv

/-- The exponent count of Step 3: for `e^{-100b} T ≥ e^{20b}` and `b` large, the test is in range and its probability with the
nets is at most `exp(19M - 5Mb)`. -/
lemma step3_arith {cg : ℝ} (hcg : 0 < cg) (hM : 2 ≤ M) {b T : ℝ} (hb0 : 0 ≤ b)
    (hb : Real.log (2 * Real.exp 1 / cg) ≤ 10 * b) (hT : Real.exp (20 * b) ≤ Real.exp (-(100 * b)) * T) :
    Real.exp 1 ≤ ((M - 1 : ℕ) : ℝ) * (cg / M * Real.exp (-(100 * b)) * T) ∧
      8 * 9 ^ (4 * M) * (Real.exp 1 / (((M - 1 : ℕ) : ℝ) * (cg / M * Real.exp (-(100 * b)) * T))) ^ (M - 1) ≤
        Real.exp (19 * M - 5 * M * b) := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have he10 : 2 * Real.exp 1 / cg ≤ Real.exp (10 * b) := by
    rw [← Real.exp_log (by positivity : 0 < 2 * Real.exp 1 / cg)]
    exact Real.exp_le_exp.2 hb
  have he1 : Real.exp 1 * Real.exp (10 * b) ≤ cg / 2 * Real.exp (20 * b) := by
    have e20 : Real.exp (20 * b) = Real.exp (10 * b) * Real.exp (10 * b) := by rw [← Real.exp_add]; ring_nf
    rw [div_le_iff₀ hcg] at he10
    rw [e20]
    nlinarith [Real.exp_pos (10 * b), Real.exp_pos 1]
  set D := ((M - 1 : ℕ) : ℝ) * (cg / M * Real.exp (-(100 * b)) * T) with hD
  have hD' : cg / 2 * Real.exp (20 * b) ≤ D := by
    rw [hD, hM1]
    have h1 : cg / 2 ≤ (M - 1) * (cg / M) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    calc cg / 2 * Real.exp (20 * b) ≤ (M - 1) * (cg / M) * (Real.exp (-(100 * b)) * T) :=
          mul_le_mul h1 hT (Real.exp_pos _).le (by nlinarith [hcg])
      _ = _ := by ring
  have hDe : Real.exp 1 * Real.exp (10 * b) ≤ D := he1.trans hD'
  have h10 : 1 ≤ Real.exp (10 * b) := Real.one_le_exp (by linarith)
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDe
  refine ⟨le_trans (by nlinarith [Real.exp_pos 1]) hDe, ?_⟩
  have hr : Real.exp 1 / D ≤ Real.exp (-(10 * b)) := by
    rw [div_le_iff₀ hDpos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hpow : (Real.exp 1 / D) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * -(10 * b)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hr _
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h9 : (9 : ℝ) ^ (4 * M) ≤ Real.exp (16 * M) := by
    have h94 : (9 : ℝ) ≤ Real.exp 4 := by
      have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [e4]
      nlinarith
    calc (9 : ℝ) ^ (4 * M) ≤ Real.exp 4 ^ (4 * M) := pow_le_pow_left₀ (by norm_num) h94 _
      _ = Real.exp (16 * M) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    rw [e3]
    nlinarith
  calc 8 * 9 ^ (4 * M) * (Real.exp 1 / D) ^ (M - 1) ≤ Real.exp 3 * Real.exp (16 * M) *
        Real.exp (((M - 1 : ℕ) : ℝ) * -(10 * b)) := by
        gcongr
    _ = Real.exp (3 + 16 * M + ((M - 1 : ℕ) : ℝ) * -(10 * b)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (19 * M - 5 * M * b) := by
        refine Real.exp_le_exp.2 ?_
        rw [hM1]
        nlinarith

/-- A triple in the star of `y`, avoiding `q`, inside a local region of `x` when `y` is within one step of `x`. -/
lemma star_triple_region {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 2 ≤ n) {x y : Λ}
    {Ω : Finset (Fin 3 → ℤ)} (hΩ : M5.IsLocalRegion Λ x.1 Ω) (hxy : Site.norm1 (x.1 - y.1) ≤ 1) (q : Fin 3 → ℤ)
    (hq : q ≠ y.1) :
    ∃ A : Finset Λ, A ⊆ Ω.subtype (· ∈ Λ) ∧ A.card = 3 ∧ ∀ w ∈ A, (w = y ∨ (nnGraph Λ).Adj y w) ∧ w.1 ≠ q := by
  obtain ⟨A, hA3, hA⟩ := exists_triple hΛ hn y q hq
  exact ⟨A, fun w hw => mem_region hΩ (norm1_two hxy (hA w hw).2.2), hA3, fun w hw => ⟨(hA w hw).1, (hA w hw).2.1⟩⟩

lemma ne_add_one (p : Fin 3 → ℤ) : p + 1 ≠ p := fun h => by
  have := congrFun h 0
  simp at this

/-- **Steps 1-3 for (9.6).** -/
theorem pair_step' (hD : QD.M5Deletion.Stmt) (hN : QD.M2NetsClaim.Stmt) (hB : QD.M5BallClaim.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) (cg Cg Cz : ℝ) (hcg : 0 < cg) :
    ∃ K b₁ : ℝ, ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ →
    ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ b : ℝ, b₁ ≤ b → ∀ (x y : Λ) (Ωx Ωy : Finset (Fin 3 → ℤ)), x ≠ y →
      M5.IsLocalRegion Λ x.1 Ωx → M5.IsLocalRegion Λ y.1 Ωy →
      μ {H | (∀ A ⊆ Ωx.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
          (∀ A ⊆ Ωy.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
          Real.exp (500 * b) < matOpNorm (block (matResolvent H z) x y)} ≤
        ENNReal.ofReal (Real.exp (K * M - M * b)) := by
  refine ⟨19, max 1 (Real.log (2 * Real.exp 1 / cg)), 16, fun M hM n Λ hΛ μ hμ z hz _ b hb x y Ωx Ωy _ hΩx hΩy => ?_⟩
  obtain ⟨v, hsym, hdiag, hadj, -, rfl⟩ := hμ
  have hn := two_le_side hΛ hΩx
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hbl : Real.log (2 * Real.exp 1 / cg) ≤ 10 * b := by
    have := (le_max_right _ _).trans hb
    linarith
  obtain ⟨Ax, hAxΩ, hAx3, hAx⟩ := star_triple_region hΛ hn hΩx (y := x) (by simp [Site.norm1]) (x.1 + 1)
    (ne_add_one _)
  obtain ⟨Ay, hAyΩ, hAy3, hAy⟩ := star_triple_region hΛ hn hΩy (y := y) (by simp [Site.norm1]) (y.1 + 1)
    (ne_add_one _)
  set T := Real.exp (500 * b) / 8 with hT
  have hTpos : 0 < T := by positivity
  have hT20 : Real.exp (20 * b) ≤ Real.exp (-(100 * b)) * T := by
    rw [hT, mul_div_assoc', ← Real.exp_add, le_div_iff₀ (by norm_num)]
    have : Real.exp (20 * b) * 8 ≤ Real.exp (20 * b) * Real.exp (380 * b) := by
      gcongr
      have := Real.add_one_le_exp (380 * b)
      linarith
    rw [← Real.exp_add] at this
    refine this.trans (le_of_eq ?_)
    ring_nf
  obtain ⟨hsmall, hbound⟩ := step3_arith hcg (by omega : 2 ≤ M) (by linarith) hbl hT20
  have key := block_bound hD hB hI hN (fun p q => √(v p q)) (fun p q => by rw [hsym]) hz hM ∅ (by simp)
    (Finset.notMem_empty x) (Finset.notMem_empty y) (A₁ := Ax) (A₂ := Ay) (fun _ _ => Finset.notMem_empty _)
    (fun _ _ => Finset.notMem_empty _) (by positivity : 0 < cg / M)
    (fun w hw => var_star hcg v hsym hdiag hadj (hAx w hw).1) (fun w hw => var_star hcg v hsym hdiag hadj (hAy w hw).1)
    hTpos hsmall
  refine le_trans (measure_mono ?_) (key.trans (ENNReal.ofReal_le_ofReal (hbound.trans (Real.exp_le_exp.2 ?_))))
  · rintro H ⟨h1, h2, h3⟩
    refine ⟨h1 Ax hAxΩ hAx3, h2 Ay hAyΩ hAy3, ?_⟩
    rw [decouple_empty, hT]
    linarith
  · have : (0 : ℝ) ≤ M * b := by positivity
    linarith

end QD.M5Directions
