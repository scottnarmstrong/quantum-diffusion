module

public import QD.Proofs.M11Interior.Base
public import QD.Proofs.M11Interior.Facts

/-!
# Lemma 16.7: comparison of the remainders on a good cube and a good subcube (proof of Lemma 16.7)

Near a centre which is far from the artificial faces of the subcube `Λ'`, the remainder of `Λ` at `E` and the remainder of
`Λ'` at `E + iJ^{-10}` differ by `2J^{-4}`, and the traces at these sites differ by little.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

variable {M : ℕ} {Λ Λ' : Finset Site}

/-- `T` for the trace field `g`. -/
noncomputable def tMat (Λ : Finset Site) (J E : ℝ) (g : Λ → ℂ) : Matrix Λ Λ ℂ :=
  slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E))

/-- `X = 𝒳(G, G^*)` for the trace field `g` at the parameter `z`. -/
noncomputable def xMat (cf : Cond) (J : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) z g)
    (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) z g)ᴴ

/-- A site of the subcube whose neighbours in the cube lie in the subcube: the rows of the two matrices agree there. -/
def Inner (Λ Λ' : Finset Site) (y : Site) : Prop :=
  y ∈ Λ' ∧ ∀ w ∈ Λ, supDist y w ≤ 1 → w ∈ Λ'

/-- What is used of Lemma 6.17 for the pair `(Λ, Λ')`. -/
structure AgreeFacts (h : Λ' ⊆ Λ) (J η : ℝ) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (G₂ : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (g₁ : Λ → ℂ) (g₂ : Λ' → ℂ) : Prop where
  norm₁ : ‖G₁‖ ≤ J ^ 10
  norm₂ : ‖G₂‖ ≤ J ^ 10
  close : ∀ x : Λ', (∀ y ∈ Λ, ¬ Inner Λ Λ' y → 2 * J ^ (52 : ℝ) ≤ supDist x.1 y) →
    ‖g₂ x - g₁ ⟨x.1, h x.2⟩‖ +
        matOpNorm (siteProj M (⟨x.1, h x.2⟩ : Λ) * (G₁ - extendByZero G₂)) +
        matOpNorm ((G₁ - extendByZero G₂) * siteProj M (⟨x.1, h x.2⟩ : Λ)) ≤ η

/-- The conclusion of Lemma 6.17 for a cube and a subcube at the same Brownian input and the same parameter, at the
exponent `N` with constant `CN`. -/
def AgreeAt (B N CN J : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) →
  ∀ (Λ Λ' : Finset Site) (h : Λ' ⊆ Λ) (n' : ℕ), IsCubeOfSide Λ n → IsCubeOfSide Λ' n' → n' ≤ n →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M → ∀ {Ω : Type} (W : LatticeDirection M → NNReal → Ω → ℝ) (s : NNReal) (ω : Ω) (E : ℝ), |E| ≤ 2 →
  ∀ (g₁ : Λ → ℂ) (g₂ : Λ' → ℂ),
    let H₁ := hermitianBM (walkMatrix cf Λ) W s ω
    let H₂ := hermitianBM (walkMatrix cf Λ') W s ω
    H₁.IsHermitian → H₂.IsHermitian → IsRangeOne H₁ → IsRangeOne H₂ → ‖H₁‖ ≤ J → ‖H₂‖ ≤ J →
    IsUpperSolution H₁ (walkMatrix cf Λ) (timeOf J) (auxParam E J) g₁ →
    IsUpperSolution H₂ (walkMatrix cf Λ') (timeOf J) (auxParam E J) g₂ →
    AgreeFacts h J (CN * (n : ℝ) ^ (-N))
      (shiftedResolvent H₁ (walkMatrix cf Λ) (timeOf J) (auxParam E J) g₁)
      (shiftedResolvent H₂ (walkMatrix cf Λ') (timeOf J) (auxParam E J) g₂) g₁ g₂

/-- Lemma 6.17 at large lengths: every exponent has a constant. -/
def AgreeClause (B : ℝ) : Prop :=
  ∃ J₀ : ℝ, ∀ N : ℝ, 0 < N → ∃ CN : ℝ, 0 < CN ∧ ∀ J : ℝ, J₀ ≤ J → 0 ≤ J → AgreeAt B N CN J

/-- Sites within `J^{90}` of the centre are far from the artificial faces. -/
lemma far_faces {J : ℝ} (hJ : 1000 ≤ J) {c : Site} (hdeep : Deep c Λ Λ' (2 * J ^ 90)) {x : Site}
    (hx : (supDist c x : ℝ) ≤ J ^ 90) :
    ∀ y ∈ Λ, ¬ Inner Λ Λ' y → 2 * J ^ (52 : ℝ) ≤ supDist x y := by
  intro y hy hyA
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h52 : 2 * J ^ (52 : ℝ) ≤ J ^ 90 - 1 := by
    have e : J ^ (52 : ℝ) = J ^ 52 := by exact_mod_cast Real.rpow_natCast J 52
    rw [e]
    have h1 : (1 : ℝ) ≤ J ^ 52 := one_le_pow₀ hJ1
    have h2 : 3 * J ^ 52 ≤ J ^ 53 := by
      rw [pow_succ' J 52]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : J ^ 53 ≤ J ^ 90 := pow_le_pow_right₀ hJ1 (by norm_num)
    linarith
  have key : ∀ w ∈ Λ, supDist y w ≤ 1 → w ∉ Λ' → J ^ 90 - 1 ≤ (supDist x y : ℝ) := by
    intro w hw hyw hwn
    have h1 : 2 * J ^ 90 < (supDist c w : ℝ) := not_le.1 fun h => hwn (hdeep w hw h)
    have h2 : (supDist c w : ℝ) ≤ supDist c x + supDist x y + supDist y w := by
      have a := QD.Lib.Walk.supDist_triangle c x w
      have b := QD.Lib.Walk.supDist_triangle x y w
      exact_mod_cast a.trans ((Nat.add_le_add_left b _).trans_eq (add_assoc _ _ _).symm)
    have h3 : (supDist y w : ℝ) ≤ 1 := by exact_mod_cast hyw
    linarith
  refine h52.trans ?_
  by_cases hy' : y ∈ Λ'
  · have : ¬ ∀ w ∈ Λ, supDist y w ≤ 1 → w ∈ Λ' := fun h => hyA ⟨hy', h⟩
    push Not at this
    obtain ⟨w, hw, hyw, hwn⟩ := this
    exact key w hw hyw hwn
  · exact key y hy (by rw [QD.Lib.Walk.supDist_self]; exact zero_le_one) hy'

section Pair

variable {cf : Cond} {J E CF η v₀ : ℝ} {h : Λ' ⊆ Λ}
  {H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H₂ : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ}
  {g₁E g₁z : Λ → ℂ} {g₂E g₂z : Λ' → ℂ} {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {G₂ : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ}

/-- The entries of the resolvent difference at the sites of the subcube far from the faces. -/
lemma delta_entries (hg : AgreeFacts h J η G₁ G₂ g₁z g₂z) (b : Λ')
    (hb : ∀ y ∈ Λ, ¬ Inner Λ Λ' y → 2 * J ^ (52 : ℝ) ≤ supDist b.1 y) :
    ‖g₂z b - g₁z ⟨b.1, h b.2⟩‖ ≤ η ∧
      (∀ (a : Λ) i j, ‖(G₁ - (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (⟨b.1, h b.2⟩, i) (a, j)‖ ≤ η) ∧
      ∀ (a : Λ) i j, ‖(G₁ - (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (a, i) (⟨b.1, h b.2⟩, j)‖ ≤ η := by
  have hk := hg.close b hb
  have h0 : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, 0 ≤ matOpNorm A := fun A => norm_nonneg _
  have e : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, matOpNorm A = ‖A‖ := fun A => by
    rw [matOpNorm, Matrix.cstar_norm_def]
  set Δ := G₁ - (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hΔ
  set x : Λ := ⟨b.1, h b.2⟩ with hx
  refine ⟨?_, fun a i j => ?_, fun a i j => ?_⟩
  · linarith [h0 (siteProj M x * Δ), h0 (Δ * siteProj M x)]
  · have e1 : (siteProj M x * Δ) (x, i) (a, j) = Δ (x, i) (a, j) := by
      rw [siteProj, Matrix.diagonal_mul, ite_eq_left rfl, one_mul]
    rw [← e1]
    refine (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans ?_
    rw [← e]
    linarith [norm_nonneg (g₂z b - g₁z x), h0 (Δ * siteProj M x)]
  · have e1 : (Δ * siteProj M x) (a, i) (x, j) = Δ (a, i) (x, j) := by
      rw [siteProj, Matrix.mul_diagonal, ite_eq_left rfl, mul_one]
    rw [← e1]
    refine (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans ?_
    rw [← e]
    linarith [norm_nonneg (g₂z b - g₁z x), h0 (siteProj M x * Δ)]

lemma norm_extend_entry_le (G : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (p q : Λ × Fin M) :
    ‖(extendByZero G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ≤ ‖G‖ := by
  unfold extendByZero
  split_ifs
  · exact QD.Lib.Walk.norm_entry_le_norm _ _ _
  · rw [norm_zero]
    exact norm_nonneg _

/-- The mass ratios are close if the traces are. -/
lemma massRatio_sub_le {E v₀ δ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ vStarReal E) {a b : ℂ} (hab : ‖a - b‖ ≤ δ) :
    ‖((a.im / vStarReal E : ℝ) : ℂ) - ((b.im / vStarReal E : ℝ) : ℂ)‖ ≤ δ / v₀ := by
  have hv' : 0 < vStarReal E := hv₀.trans_le hv
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hv',
    ← Complex.sub_im]
  exact div_le_div₀ ((norm_nonneg _).trans hab) ((Complex.abs_im_le_norm _).trans hab) hv₀ hv

/-- The move of `T` from `E` to `E + iJ^{-10}`. -/
lemma tMat_sub_le (hJ : 1000 ≤ J) (hv₀ : 0 < v₀) (hv : v₀ ≤ vStarReal E) (hJv : 8 / v₀ ≤ J) (a : Site) {n : ℕ}
    (hℓ : ellOf J + 1 ≤ n) (g g' : cube a n → ℂ) (hg : ∀ x, ‖g' x - g x‖ ≤ J⁻¹ ^ 7) :
    ‖tMat (cube a n) J E g' - tMat (cube a n) J E g‖ ≤ J⁻¹ ^ 6 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hu : 0 ≤ J⁻¹ ^ 7 / v₀ := div_nonneg (pow_nonneg (inv_nonneg.2 hJ0.le) _) hv₀.le
  have e : tMat (cube a n) J E g' - tMat (cube a n) J E g =
      Matrix.diagonal (fun x => ((massRatio g' (vStarReal E) x : ℝ) : ℂ) - (massRatio g (vStarReal E) x : ℝ)) *
        slidingAverage (cube a n) (ellOf J) := by
    unfold tMat slidingTransform
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]
    congr 2
    funext x
    ring
  have hd : ‖Matrix.diagonal (fun x => ((massRatio g' (vStarReal E) x : ℝ) : ℂ) -
      (massRatio g (vStarReal E) x : ℝ))‖ ≤ J⁻¹ ^ 7 / v₀ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hu).2 fun x => massRatio_sub_le hv₀ hv (hg x)
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hd (slidingAverage_nice a hℓ).1 (norm_nonneg _) hu).trans ?_)
  have h1 : J⁻¹ ^ 7 / v₀ * 8 = (8 / v₀) * J⁻¹ ^ 7 := by ring
  rw [h1]
  refine (mul_le_mul_of_nonneg_right hJv (pow_nonneg (inv_nonneg.2 hJ0.le) _)).trans ?_
  have h2 := pow_inv_le hJ (a := 1) (b := 7) (d := 6) (by norm_num)
  rwa [pow_one] at h2

end Pair

/-- The facts of the move from `E` to `E + iJ^{-10}` on one good cube. -/
structure MoveFacts (cf : Cond) (J E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gE gz : Λ → ℂ) : Prop where
  unit : IsUnit (wMat (walkMatrix cf Λ) (J ^ 2)⁻¹ (xMat cf J H' (auxParam E J) gz))
  inv : ‖(wMat (walkMatrix cf Λ) (J ^ 2)⁻¹ (xMat cf J H' (auxParam E J) gz))⁻¹‖ ≤ 4
  T : ‖tMat Λ J E gz‖ ≤ 3
  X : ‖xMat cf J H' (auxParam E J) gz‖ ≤ J ^ 3
  R : ‖remMat (walkMatrix cf Λ) (J ^ 2)⁻¹ (tMat Λ J E gz) (xMat cf J H' (auxParam E J) gz) -
    remMat (walkMatrix cf Λ) (J ^ 2)⁻¹ (tMat Λ J E gE) (xMat cf J H' (E : ℂ) gE)‖ ≤ J⁻¹ ^ 4

lemma move_facts {cf : Cond} (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {J E CF v₀ : ℝ} (hJ : 1000 ≤ J)
    (hv₀ : 0 < v₀) (hv : v₀ ≤ vStarReal E) (hJv : 8 / v₀ ≤ J) (a : Site) {n : ℕ} (hℓ : ellOf J + 1 ≤ n)
    {H' : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ} {gE gz : cube a n → ℂ} (hf : CubeFacts cf J E CF H' gE gz) :
    MoveFacts cf J E H' gE gz := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hS := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic (walkMatrix cf (cube a n)) QD.Lib.Walk.walkMatrix_symm
    (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum
  have h1n : ‖(1 : Matrix (cube a n) (cube a n) ℂ)‖ ≤ 1 := (Nice.one (d := fun _ _ : cube a n => (0 : ℝ))).1
  have hT : ‖tMat (cube a n) J E gE‖ ≤ 2 := by
    have h1 := norm_le_norm_sub_add (tMat (cube a n) J E gE) 1
    have h2 : ‖tMat (cube a n) J E gE - 1‖ ≤ 1 := hf.T
    linarith
  obtain ⟨hu, hi, hT', hR⟩ := close hJ (walkMatrix cf (cube a n)) hS (tMat (cube a n) J E gE) (tMat (cube a n) J E gz)
    (xMat cf J H' (E : ℂ) gE) (xMat cf J H' (auxParam E J) gz) hT
    (tMat_sub_le hJ hv₀ hv hJv a hℓ gE gz hf.dg) hf.tauX hf.dX hf.unit hf.inv
  refine ⟨hu, hi, hT', ?_, hR⟩
  have hXE : ‖xMat cf J H' (E : ℂ) gE‖ ≤ 2 * J ^ 2 := by
    have h := hf.tauX
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hJ0.le 2)),
      inv_mul_le_iff₀ (pow_pos hJ0 2), mul_comm] at h
    exact h
  have h1 := norm_le_norm_sub_add (xMat cf J H' (auxParam E J) gz) (xMat cf J H' (E : ℂ) gE)
  have h2 : ‖xMat cf J H' (auxParam E J) gz - xMat cf J H' (E : ℂ) gE‖ ≤ 1 :=
    hf.dX.trans (inv_pow_le_one hJ 5)
  have h3 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJ1
  have h4 : 3 * J ^ 2 ≤ J ^ 3 := by
    rw [pow_succ' J 2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The data of `T` and `X` on the two cubes agree near the centre, and so do the remainders (proof of Lemma
16.7). -/
lemma pair_remainder {cf : Cond} (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {J E v₀ CN : ℝ}
    (hJ : 1000 ≤ J) (hv₀ : 0 < v₀) (hv : v₀ ≤ vStarReal E) (hJv : 8 / v₀ ≤ J) (hCN : 0 ≤ CN) (hJC : CN ≤ J)
    (a a' : Site) {n n' : ℕ} (h : cube a' n' ⊆ cube a n) (hℓ : ellOf J + 1 ≤ n) (hℓ' : ellOf J + 1 ≤ n')
    (hn' : J ^ 100 ≤ (n : ℝ)) (hnn : n' ≤ n) (hℓJ : (ellOf J : ℝ) * 16 ≤ J) (hM : 1 ≤ M) (hMJ : (M : ℝ) ≤ J) (c : Site)
    (hdeep : Deep c (cube a n) (cube a' n') (2 * J ^ 90))
    {H₁ : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ} {H₂ : Matrix (cube a' n' × Fin M) (cube a' n' × Fin M) ℂ}
    {g₁E g₁z : cube a n → ℂ} {g₂E g₂z : cube a' n' → ℂ} {CF : ℝ} (hf₁ : CubeFacts cf J E CF H₁ g₁E g₁z)
    (hf₂ : CubeFacts cf J E CF H₂ g₂E g₂z)
    (hg : AgreeFacts h J (CN * (n : ℝ) ^ (-(10 : ℝ)))
      (shiftedResolvent H₁ (walkMatrix cf (cube a n)) (timeOf J) (auxParam E J) g₁z)
      (shiftedResolvent H₂ (walkMatrix cf (cube a' n')) (timeOf J) (auxParam E J) g₂z) g₁z g₂z) :
    Half (siteGeo h c).ι (siteGeo h c).ρ
      (remMat (walkMatrix cf (cube a n)) (J ^ 2)⁻¹ (tMat (cube a n) J E g₁E) (xMat cf J H₁ (E : ℂ) g₁E))
      (remMat (walkMatrix cf (cube a' n')) (J ^ 2)⁻¹ (tMat (cube a' n') J E g₂z) (xMat cf J H₂ (auxParam E J) g₂z))
      (J ^ 90 / 2) (2 * J⁻¹ ^ 4) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hinv : (0 : ℝ) ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  have m1 := move_facts hc hdeg hJ hv₀ hv hJv a hℓ hf₁
  have m2 := move_facts hc hdeg hJ hv₀ hv hJv a' hℓ' hf₂
  set η : ℝ := CN * (n : ℝ) ^ (-(10 : ℝ)) with hη
  have hn0 : (0 : ℝ) < n := (pow_pos hJ0 100).trans_le hn'
  have hη0 : 0 ≤ η := mul_nonneg hCN (Real.rpow_nonneg hn0.le _)
  have hηn : η = CN * (n : ℝ)⁻¹ ^ 10 := by
    rw [hη]
    congr 1
    exact_mod_cast rpow_neg_nat hn0.le 10
  have hni : (n : ℝ)⁻¹ ≤ J⁻¹ ^ 100 := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos hJ0 100) hn'
  have hni0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn0.le
  -- a smallness bound for the agreement errors
  have hηJ : η ≤ J⁻¹ ^ 999 := by
    rw [hηn]
    refine (mul_le_mul hJC (pow_le_pow_left₀ hni0 hni 10) (pow_nonneg hni0 _) hJ0.le).trans ?_
    rw [← pow_mul]
    have h1 := pow_inv_le hJ (a := 1) (b := 100 * 10) (d := 999) (by norm_num)
    rwa [pow_one] at h1
  have hdeep' : ∀ b : cube a' n', (supDist c b.1 : ℝ) ≤ J ^ 90 →
      ∀ y ∈ cube a n, ¬ Inner (cube a n) (cube a' n') y → 2 * J ^ (52 : ℝ) ≤ supDist b.1 y :=
    fun b hb => far_faces hJ hdeep hb
  have h90 : 1000 * J ^ 80 ≤ J ^ 90 := by
    have e : J ^ 90 = J ^ 10 * J ^ 80 := by rw [← pow_add]
    rw [e]
    refine mul_le_mul_of_nonneg_right (hJ.trans ?_) (pow_nonneg hJ0.le _)
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  have hJ80 : J ≤ J ^ 80 := by
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  have h2R : J ^ 90 + J ≤ 2 * J ^ 90 := by
    have : J ≤ J ^ 90 := by
      conv_lhs => rw [← pow_one J]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
    linarith
  -- the walk and the sliding average
  have hS := loc_walk cf hc hdeg h c (R0 := J ^ 90) hdeep (by linarith)
  have hℓ0 : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
  have hQ := loc_sliding a a' hℓ hℓ' h c (R0 := J ^ 90) hdeep (by linarith)
  have hQ' : Loc (siteGeo h c) (slidingAverage (cube a n) (ellOf J)) (slidingAverage (cube a' n') (ellOf J))
      (J ^ 90) 8 J 0 := hQ.mono le_rfl le_rfl (by linarith) le_rfl
  -- the mass ratios
  have hgz : ∀ (Q : Finset Site) (H : Matrix (Q × Fin M) (Q × Fin M) ℂ) (z : ℂ) (g : Q → ℂ),
      SolvesShifted H (walkMatrix cf Q) (timeOf J) z g →
      ‖shiftedResolvent H (walkMatrix cf Q) (timeOf J) z g‖ ≤ J ^ 10 →
      ∀ x, ‖((massRatio g (vStarReal E) x : ℝ) : ℂ) - 1‖ ≤ J ^ 11 := by
    intro Q H z g hsolv hG x
    have h1 : ‖g x‖ ≤ J ^ 10 := by
      rw [hsolv.2 x]
      exact (QD.Lib.SiteBounds.norm_siteTrace_le _ x).trans hG
    have h2 : ‖((massRatio g (vStarReal E) x : ℝ) : ℂ)‖ ≤ J ^ 10 / v₀ := by
      rw [massRatio, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hv₀.trans_le hv)]
      exact div_le_div₀ (pow_nonneg hJ0.le _) ((Complex.abs_im_le_norm _).trans h1) hv₀ hv
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h3 : J ^ 10 / v₀ ≤ J ^ 10 * (J / 8) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hJ0.le _)
      rw [div_le_iff₀ hv₀] at hJv
      rw [inv_le_iff_one_le_mul₀ hv₀]
      linarith
    have h4 : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ hJ1
    have h5 : J ^ 11 = J ^ 10 * J := pow_succ J 10
    have h6 : J ^ 10 * 8 ≤ J ^ 10 * J := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : J ^ 10 * (J / 8) = J ^ 10 * J / 8 := by ring
    linarith
  have hD : Loc (siteGeo h c)
      (Matrix.diagonal fun x => ((massRatio g₁z (vStarReal E) x : ℝ) : ℂ) - 1)
      (Matrix.diagonal fun x => ((massRatio g₂z (vStarReal E) x : ℝ) : ℂ) - 1)
      (J ^ 90) (J ^ 11) 0 (J⁻¹ ^ 299) := by
    refine Loc.diag (G := siteGeo h c) (pow_nonneg hJ0.le _) (pow_nonneg hinv _)
      (hgz _ H₁ _ g₁z hf₁.upper.2.1 hg.norm₁) (hgz _ H₂ _ g₂z hf₂.upper.2.1 hg.norm₂) fun b hb => ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    have h1 := (delta_entries hg b (hdeep' b hb)).1
    refine (massRatio_sub_le hv₀ hv h1).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    have h2 : v₀⁻¹ ≤ J := by
      rw [div_le_iff₀ hv₀] at hJv
      rw [inv_le_iff_one_le_mul₀ hv₀]
      linarith
    refine (mul_le_mul h2 hηJ hη0 hJ0.le).trans ?_
    have h3 := pow_inv_le hJ (a := 1) (b := 999) (d := 299) (by norm_num)
    rwa [pow_one] at h3
  -- the two-resolvent matrices
  have hboth : Half (siteGeo h c).ι (siteGeo h c).ρ (xMat cf J H₁ (auxParam E J) g₁z)
        (xMat cf J H₂ (auxParam E J) g₂z) (J ^ 90) (J⁻¹ ^ 300) ∧
      Half (siteGeo h c).ι (siteGeo h c).ρ (xMat cf J H₁ (auxParam E J) g₁z)ᵀ
        (xMat cf J H₂ (auxParam E J) g₂z)ᵀ (J ^ 90) (J⁻¹ ^ 300) := by
    have hJ10 : (0 : ℝ) ≤ J ^ 10 := pow_nonneg hJ0.le _
    have hh := twoRes_half hM h c (R0 := J ^ 90) hη0 hJ10
      (shiftedResolvent H₁ (walkMatrix cf (cube a n)) (timeOf J) (auxParam E J) g₁z)
      (shiftedResolvent H₂ (walkMatrix cf (cube a' n')) (timeOf J) (auxParam E J) g₂z) hg.norm₁
      (fun p q => (norm_extend_entry_le _ p q).trans hg.norm₂)
      (fun b hb => (delta_entries hg b (hdeep' b hb)).2.1) (fun b hb => (delta_entries hg b (hdeep' b hb)).2.2)
    have herr : (Fintype.card (cube a n) : ℝ) * (Fintype.card (cube a' n') : ℝ) *
        (M * (η * J ^ 10) + M * (J ^ 10 * η)) ≤ J⁻¹ ^ 300 := by
      have hcard : ∀ (b : Site) (m : ℕ), Fintype.card (cube b m) = m ^ 3 := fun b m => by
        rw [Fintype.card_coe, cube, box, Pi.card_Icc]
        simp
      rw [hcard, hcard]
      push_cast
      have hn3 : ((n' : ℝ)) ^ 3 ≤ (n : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnn) 3
      have h1 : (n : ℝ) ^ 3 * (n' : ℝ) ^ 3 * (M * (η * J ^ 10) + M * (J ^ 10 * η)) ≤
          (n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (J * (η * J ^ 10) + J * (J ^ 10 * η)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hn3 (by positivity)) (add_le_add
          (mul_le_mul_of_nonneg_right hMJ (mul_nonneg hη0 hJ10))
          (mul_le_mul_of_nonneg_right hMJ (mul_nonneg hJ10 hη0))) ?_ (by positivity)
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hη0 hJ10))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hJ10 hη0))
      have h2 : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (J * (η * J ^ 10) + J * (J ^ 10 * η)) =
          (2 * CN) * J ^ 11 * (n : ℝ)⁻¹ ^ 4 := by
        rw [hηn]
        have hne : (n : ℝ) ≠ 0 := hn0.ne'
        have e : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (n : ℝ)⁻¹ ^ 10 = (n : ℝ)⁻¹ ^ 4 := by
          rw [← pow_add, inv_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hne), eq_inv_mul_iff_mul_eq₀
            (pow_ne_zero _ hne), ← pow_add]
        rw [← e]
        ring
      have h3 : (2 * CN) * J ^ 11 * (n : ℝ)⁻¹ ^ 4 ≤ J ^ 13 * J⁻¹ ^ 400 := by
        have h4 : 2 * CN ≤ J ^ 2 := by
          rw [sq]
          exact mul_le_mul (by linarith) hJC hCN hJ0.le
        have h5 : (n : ℝ)⁻¹ ^ 4 ≤ J⁻¹ ^ 400 := by
          refine (pow_le_pow_left₀ hni0 hni 4).trans_eq ?_
          rw [← pow_mul]
        refine mul_le_mul ?_ h5 (pow_nonneg hni0 _) (pow_nonneg hJ0.le _)
        exact (mul_le_mul_of_nonneg_right h4 (pow_nonneg hJ0.le _)).trans_eq (by rw [← pow_add])
      exact h1.trans (h2.le.trans (h3.trans (pow_inv_le hJ (by norm_num))))
    exact ⟨hh.1.mono le_rfl herr, hh.2.mono le_rfl herr⟩
  have hX : Lp (siteGeo h c) J (xMat cf J H₁ (auxParam E J) g₁z) (xMat cf J H₂ (auxParam E J) g₂z) (J ^ 90)
      3 33 300 := by
    have hnice : ∀ (Q : Finset Site) (H : Matrix (Q × Fin M) (Q × Fin M) ℂ) (z : ℂ) (g : Q → ℂ),
        SolvesShifted H (walkMatrix cf Q) (timeOf J) z g → IsRangeOne H → ‖H‖ ≤ J →
        ‖shiftedResolvent H (walkMatrix cf Q) (timeOf J) z g‖ ≤ J ^ 10 → ‖xMat cf J H z g‖ ≤ J ^ 3 →
        Nice (fun x y : Q => (supDist x.1 y.1 : ℝ)) (xMat cf J H z g) (J ^ 3) (J ^ 33) := by
      intro Q H z g hsolv hr hH hG hXn
      have hG' := resolvent_nice hsolv hr hJ hMJ hH hG
      have h := twoRes_nice hM _ hG hXn hG'
      refine ⟨h.1, fun φ hφ => (h.2 φ hφ).trans_eq ?_⟩
      rw [← pow_add]
    refine ⟨hnice _ H₁ _ g₁z hf₁.upper.2.1 hf₁.range hf₁.norm hg.norm₁ m1.X,
      hnice _ H₂ _ g₂z hf₂.upper.2.1 hf₂.range hf₂.norm hg.norm₂ m2.X, hboth.1, hboth.2⟩
  have hbase := agree (siteGeo h c) hJ (walkMatrix cf (cube a n)) (walkMatrix cf (cube a' n'))
    (slidingAverage (cube a n) (ellOf J))
    (Matrix.diagonal fun x => ((massRatio g₁z (vStarReal E) x : ℝ) : ℂ) - 1) (xMat cf J H₁ (auxParam E J) g₁z)
    (slidingAverage (cube a' n') (ellOf J))
    (Matrix.diagonal fun x => ((massRatio g₂z (vStarReal E) x : ℝ) : ℂ) - 1) (xMat cf J H₂ (auxParam E J) g₂z)
    hS hQ' hD hX hS.left.1 hS.right.1 m1.T m2.T m1.unit m2.unit m1.inv m2.inv
  have hrad : J ^ 90 / 2 ≤ J ^ 90 - 5 * J ^ 80 := by linarith [pow_nonneg hJ0.le 80]
  have hbase' : Half (siteGeo h c).ι (siteGeo h c).ρ
      (remMat (walkMatrix cf (cube a n)) (J ^ 2)⁻¹ (tMat (cube a n) J E g₁z) (xMat cf J H₁ (auxParam E J) g₁z))
      (remMat (walkMatrix cf (cube a' n')) (J ^ 2)⁻¹ (tMat (cube a' n') J E g₂z) (xMat cf J H₂ (auxParam E J) g₂z))
      (J ^ 90 / 2) (J⁻¹ ^ 5) := hbase.mono hrad le_rfl
  -- add the move on the large cube
  have hmove : Half (siteGeo h c).ι (siteGeo h c).ρ
      (remMat (walkMatrix cf (cube a n)) (J ^ 2)⁻¹ (tMat (cube a n) J E g₁E) (xMat cf J H₁ (E : ℂ) g₁E) -
        remMat (walkMatrix cf (cube a n)) (J ^ 2)⁻¹ (tMat (cube a n) J E g₁z) (xMat cf J H₁ (auxParam E J) g₁z))
      0 (J ^ 90 / 2) (J⁻¹ ^ 4) := by
    unfold Half
    rw [Matrix.mul_zero, sub_zero]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((norm_sub_rev _ _).trans_le m1.R)
      (norm_extMat_le (siteGeo h c).inj) (norm_nonneg _) (pow_nonneg hinv _))) (norm_ind_le _) (norm_nonneg _)
      (mul_nonneg (pow_nonneg hinv _) zero_le_one)).trans_eq (by ring)
  have hsum := Half.add hmove hbase'
  rw [show ∀ A B : Matrix (cube a n) (cube a n) ℂ, A - B + B = A from fun A B => sub_add_cancel A B, zero_add] at hsum
  refine hsum.mono le_rfl ?_
  have h5 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 := inv_pow_mono hJ (by norm_num)
  change J⁻¹ ^ 4 + J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 4
  linarith

end QD.M11Interior
