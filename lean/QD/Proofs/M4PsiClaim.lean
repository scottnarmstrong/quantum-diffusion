module

public import QD.Statements.M4.M4PsiClaim
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4WjClaim
public import QD.Lib.ColumnWeight
public import QD.Lib.Walk

/-!
# Proof of claim `M4PsiClaim` ((8.28), (8.29))

Summing over `x` first uses `M4WjClaim` at `y`; then `∑_y Im g_{s₀,y} S_{yy'} = (S Im g_{s₀})_{y'}` and `|y - y'|_∞ ≤ 1` on the
support
of `S`. The last leg is the weighted column bound at `x₀`: up to the order of the family it is (8.8), above it the column
test, and the bound with `6R²h²` follows from the column tests at `q eᵢ` and the column sum of (8.7).
-/

public section

open scoped Matrix ComplexOrder

namespace QD.M4PsiClaim

theorem prod_pow_le_one_add_sum (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (k : Fin 3 → ℕ) (q : ℕ) (hk : ∑ i, k i ≤ q) :
    ∏ i, t i ^ k i ≤ 1 + ∑ i, t i ^ q := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have hm : 0 ≤ max 1 (t j) := zero_le_one.trans (le_max_left _ _)
  have h1 : ∏ i, t i ^ k i ≤ max 1 (t j) ^ q := by
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (ht i) _) fun i _ =>
      pow_le_pow_left₀ (ht i) ((hj i (Finset.mem_univ i)).trans (le_max_right 1 _)) _) ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (le_max_left _ _) hk
  have h2 : ∀ i, 0 ≤ t i ^ q := fun i => pow_nonneg (ht i) _
  refine h1.trans ?_
  rcases le_total (t j) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h2 i)
  · rw [max_eq_right h]
    exact (Finset.single_le_sum (fun i _ => h2 i) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

/-- With geometric denominators up to order `q`, the displacement weight of order at most `q` is at most one plus the weights of
the pure orders `q eᵢ`. -/
theorem weight_le_pure (γ : ℕ → ℝ) (c : ℝ) (q : ℕ) (hγ : ∀ j ≤ q, γ j = c ^ j) (k : Fin 3 → ℕ)
    (hk : multiIndexAbs k ≤ q) (d : Fin 3 → ℤ) :
    (displacementMonomial k d : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2 ≤
      1 + ∑ i, (displacementMonomial (Pi.single i q) d : ℝ) ^ 2 / γ (multiIndexAbs (Pi.single i q)) ^ 2 := by
  have hq : ∀ i : Fin 3, multiIndexAbs (Pi.single i q) = q := by
    intro i
    simp [multiIndexAbs]
  have hsingle : ∀ i, (displacementMonomial (Pi.single i q) d : ℝ) ^ 2 / γ (multiIndexAbs (Pi.single i q)) ^ 2 =
      (((d i : ℝ) / c) ^ 2) ^ q := by
    intro i
    rw [hq, hγ q le_rfl, Lib.displacementMonomial_single, Int.cast_pow, ← div_pow, ← div_pow, ← pow_mul, ← pow_mul,
      mul_comm]
  have hmain : (displacementMonomial k d : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2 = ∏ i, (((d i : ℝ) / c) ^ 2) ^ k i := by
    have h : ∀ i, (((d i : ℝ) / c) ^ 2) ^ k i = ((d i : ℝ) ^ k i) ^ 2 / (c ^ k i) ^ 2 := by
      intro i
      rw [← pow_mul, mul_comm, pow_mul, div_pow, div_pow]
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow,
      Finset.prod_pow_eq_pow_sum, hγ _ hk, displacementMonomial, Int.cast_prod]
    simp only [Int.cast_pow, multiIndexAbs]
  rw [hmain, Finset.sum_congr rfl fun i _ => hsingle i]
  exact prod_pow_le_one_add_sum _ (fun i => sq_nonneg _) k q hk

/-- The summation of (8.29). -/
theorem sum_bound {ι : Type*} [Fintype ι] (W ImG p : ι → ℝ) (S X a1 a2 a3 : ι → ι → ℝ) (x₀ : ι) (g B1 B3 U : ℝ)
    (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (hW : ∀ y', W y' = ∑ y, S y' y * ImG y)
    (hImG : ∀ y, 0 ≤ ImG y) (hp : ∀ y, 0 ≤ p y) (ha3 : ∀ x y, 0 ≤ a3 x y)
    (ha2 : ∀ x y, 0 ≤ a2 x y) (ha2' : ∀ y y', S y y' ≠ 0 → a2 y y' ≤ g) (hg : 0 ≤ g) (hB1 : 0 ≤ B1)
    (h1 : ∀ y, ∑ x, W x * a1 x y * X x y ≤ B1 * ImG y)
    (h3 : ∑ y', W y' * (a3 y' x₀ * p y') ≤ B3 * U) :
    ∑ x, ∑ y, ∑ y', W x * X x y * S y y' * p y' * a1 x y * a2 y y' * a3 y' x₀ ≤ g * B1 * B3 * U := by
  have hre : ∑ x, ∑ y, ∑ y', W x * X x y * S y y' * p y' * a1 x y * a2 y y' * a3 y' x₀ =
      ∑ y, ∑ y', (∑ x, W x * a1 x y * X x y) * (S y y' * a2 y y' * (a3 y' x₀ * p y')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ y y', (∑ x, W x * a1 x y * X x y) * (S y y' * a2 y y' * (a3 y' x₀ * p y')) ≤
      (g * B1) * ((S y' y * ImG y) * (a3 y' x₀ * p y')) := by
    intro y y'
    have h4 : S y y' * a2 y y' ≤ S y y' * g := by
      by_cases h : S y y' = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (ha2' y y' h) (hS y y')
    have h5 : 0 ≤ a3 y' x₀ * p y' := mul_nonneg (ha3 _ _) (hp _)
    refine (mul_le_mul_of_nonneg_right (h1 y)
      (mul_nonneg (mul_nonneg (hS _ _) (ha2 _ _)) h5)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h5)
      (mul_nonneg hB1 (hImG y))).trans_eq ?_
    rw [hsymm y' y]
    ring
  rw [hre]
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hterm y y').trans ?_
  have h6 : ∑ y, ∑ y', (g * B1) * ((S y' y * ImG y) * (a3 y' x₀ * p y')) =
      (g * B1) * ∑ y', W y' * (a3 y' x₀ * p y') := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [hW y', Finset.sum_mul, Finset.mul_sum]
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hg hB1)).trans_eq ?_
  ring

/-- **Claim `M4PsiClaim`** ((8.29)). -/
theorem proof : QD.Orbitalbounds.Stmt → QD.M4WjClaim.Stmt → QD.M4PsiClaim.Stmt := by
  intro hOrb hWj cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨L₁, hL₁, hOrb'⟩ := hOrb cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨L₂, _, hWj'⟩ := hWj cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g
    hH₀ hH' hg₀ hg cont J fc qmax further hfc hcont hjump S z R G₀ G hf htf h ht hJ hdf Fams γf ordOf topOf U tests basic
    Cw hbasic htests hcase F hF G' hG' x₀ ψ hψ k₁ k₂ k₃ hk₁ hk₃ Ψ w γ2
  have hL2 : 2 ≤ L := hL₁.trans ((le_max_left _ _).trans hL)
  have hO := hOrb' ν₀ hν hν' L ((le_max_left _ _).trans hL) n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn
    hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic htests
  have hwj := hWj' ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn
    hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump Cw hbasic htests hcase F hF
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  have hR0 : (0 : ℝ) < R := zero_lt_one.trans_le hR
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hSnn : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hSsymm : ∀ x y, S x y = S y x := Lib.Walk.walkMatrix_symm
  have hSrow : ∀ x, ∑ y, S x y = 1 := Lib.Walk.walkMatrix_row_sum
  -- the trace field of the initial resolvent
  have hsolve : SolvesShifted H₀ S s₀ z g₀ := by
    rcases hg₀ with h | ⟨h0, h⟩
    · exact h.2.1
    · have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h0.symm)
      have := h.2.1
      rwa [hz] at this
  have htr : ∀ y, g₀ y = siteTrace G₀ y := hsolve.2
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiag : ∀ (y : Λ) (o : Fin M), 0 ≤ (G₀ (y, o) (y, o)).im ∧ (G₀ (y, o) (y, o)).im ≤ R := by
    intro y o
    have hentry : matImPart (block G₀ y y) o o = (((G₀ (y, o) (y, o)).im : ℝ) : ℂ) := by
      simp [matImPart, block, Complex.sub_conj]
      ring_nf
      rw [Complex.I_sq]
      ring
    have h1 := (hbasic.1.2.2 y).1.diag_nonneg (i := o)
    have h2 := (hbasic.1.2.2 y).2.1.diag_nonneg (i := o)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hentry, smul_eq_mul, mul_one,
      ← Complex.ofReal_sub, Complex.zero_le_real] at h1 h2
    exact ⟨(inv_nonneg.2 hR0.le).trans (sub_nonneg.1 h1), sub_nonneg.1 h2⟩
  have hImg : ∀ y, 0 ≤ (g₀ y).im ∧ (g₀ y).im ≤ R := by
    intro y
    have h : (g₀ y).im = (M : ℝ)⁻¹ * ∑ o : Fin M, (G₀ (y, o) (y, o)).im := by
      have h2 : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [htr, siteTrace, h2, Complex.im_ofReal_mul, Complex.im_sum]
    rw [h]
    refine ⟨mul_nonneg (inv_nonneg.2 hM0.le) (Finset.sum_nonneg fun o _ => (hdiag y o).1), ?_⟩
    rw [inv_mul_le_iff₀ hM0]
    refine (Finset.sum_le_sum fun o _ => (hdiag y o).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set W := M4.weightField S g₀ with hWdef
  have hWeq : ∀ x, W x = ∑ y, S x y * (g₀ y).im := fun x => rfl
  have hWnn : ∀ x, 0 ≤ W x := fun x => by
    rw [hWeq]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hSnn _ _) (hImg y).1
  have hWR : ∀ x, W x ≤ R := fun x => by
    rw [hWeq]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hImg y).2 (hSnn x y)).trans_eq ?_
    rw [← Finset.sum_mul, hSrow, one_mul]
  have hUnn : 0 ≤ U x₀ ψ := by
    have h : ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = (((R⁻¹ : ℝ) : ℂ) • 1) := rfl
    have h1 : (((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast (inv_nonneg.2 hR0.le))
    have h2 := ((hbasic.1.2.2 x₀).1.add h1).re_dotProduct_nonneg ψ
    rw [sub_add_cancel] at h2
    exact h2
  -- the family
  have hq1 : 1 ≤ ordOf F ∧ ordOf F ≤ topOf F ∧ (cont = true → topOf F = ordOf F) := by
    rcases hF with rfl | ⟨hc1, F', hF', rfl⟩
    · cases hcb : cont
      · have := hjump hcb
        simp only [ordOf, topOf, hcb, Bool.false_eq_true, ite_false]
        exact ⟨this.2.2.2.2.1, this.2.2.2.2.2, False.elim⟩
      · have := hcont hcb
        simp only [ordOf, topOf, hcb, ite_true]
        exact ⟨this.2.2.2.2.2.1, le_rfl, fun _ => trivial⟩
    · have h1 := hcont hc1
      have h2 := (h1.2.2.2.2.2.2.2 F' hF').1
      exact ⟨h1.2.2.2.2.2.1.trans h2, le_rfl, fun _ => rfl⟩
  have hgeo : ∃ c0 : ℝ, ∀ j ≤ ordOf F, γf F s j = c0 ^ j := by
    rcases hF with rfl | ⟨hc1, F', hF', rfl⟩
    · cases hcb : cont
      · refine ⟨htf s * L ^ (2 / 10 ^ 8 : ℝ), fun j hj => ?_⟩
        have hj' : j ≤ qstar := by simpa only [ordOf] using hj
        simp only [γf, hcb, Bool.false_eq_true, ite_false, M3.jumpDenominators, Nat.sub_eq_zero_of_le hj',
          not_lt.2 hj', Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
        rw [mul_pow, Real.rpow_mul_natCast (by linarith)]
      · refine ⟨hdf s, fun j _ => ?_⟩
        simp only [γf, hcb, ite_true, M3.familyDenominators]
    · exact ⟨M3.familyLength F'.2 M3.furtherLengthExp J (hf s) hJ, fun j _ => rfl⟩
  have htest : ∀ k : Fin 3 → ℕ, ordOf F ≤ multiIndexAbs k → multiIndexAbs k ≤ topOf F →
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm (γf F s) k G') x₀ ψ x ≤ h ^ 2 * U x₀ ψ := by
    intro k hk hk'
    have key : ∃ (θh : ℝ) (b0 f0 : ℝ) (w0 : ℝ → ℝ) (qp : ℕ) (𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ)))
        (𝒦 : Set (Finset (Fin 3 → ℤ))), θh = h ∧ (γf F s, k) ∈ 𝒯 ∧
        M4.OrbitalTestsAt 1 S g₀ G₀ G θh b0 f0 w0 qp 𝒯 𝒦 := by
      cases hcb : cont
      · have hFn : F = none := by
          rcases hF with h | ⟨h, _⟩
          · exact h
          · rw [hcb] at h
            exact absurd h (by simp)
        subst hFn
        have ht' : M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax := by
          simpa only [tests, hcb, Bool.false_eq_true, ite_false] using htests
        refine ⟨_, _, _, _, _, _, _, rfl, ?_, ht'⟩
        simp only [ordOf, topOf, hcb, Bool.false_eq_true, ite_false] at hk hk'
        exact ⟨by simp only [γf, htf, hcb, Bool.false_eq_true, ite_false], hk, hk'⟩
      · have ht' : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
          simpa only [tests, hcb, ite_true] using htests
        refine ⟨_, _, _, _, _, _, _, rfl, ?_, ht'⟩
        have htop := hq1.2.2 hcb
        have heq : multiIndexAbs k = ordOf F := le_antisymm (htop ▸ hk') hk
        rcases hF with rfl | ⟨_, F', hF', rfl⟩
        · left
          refine ⟨?_, by simpa only [ordOf] using heq⟩
          simp only [γf, hcb, ite_true]
          rfl
        · right
          exact ⟨F', hF', rfl, heq⟩
    obtain ⟨θh, b0, f0, w0, qp, 𝒯, 𝒦, rfl, hmem, hT⟩ := key
    have h := ((hT G' hG').1 x₀ ψ hψ).2 _ hmem
    unfold M4.ColumnTest at h
    rwa [one_mul] at h
  have hsum : ∑ x, M3.columnWeight G' x₀ ψ x ≤ 2 * R * h ^ 2 * U x₀ ψ :=
    (hO.1 F hF G' hG' x₀ ψ hψ 0 (by simp [multiIndexAbs])).1
  -- the column bound at `x₀`
  set p : Λ → ℝ := M3.columnWeight G' x₀ ψ with hpdef
  have hpnn : ∀ x, 0 ≤ p x := fun x => by
    rw [hpdef, M3.columnWeight, Lib.euclidNormSq_eq]
    exact sq_nonneg _
  set A : (Fin 3 → ℕ) → Λ → Λ → ℝ := fun k x y =>
    (displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γf F s (multiIndexAbs k) ^ 2 with hA
  have hAnn : ∀ k x y, 0 ≤ A k x y := fun k x y => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdisp : ∀ k, ∑ x, W x * (A k x x₀ * p x) =
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm (γf F s) k G') x₀ ψ x := fun k =>
    Finset.sum_congr rfl fun x _ => by rw [Lib.columnWeight_displace]
  have hCw : 0 ≤ Cw := by
    cases hcb : cont
    · simp only [hcb, Bool.false_eq_true, ite_false] at hcase
      exact hcase.ge
    · simp only [hcb, ite_true] at hcase
      rcases hcase with h | ⟨_, _, _, _, _, hE⟩
      · exact h.2.ge
      · exact zero_le_one.trans hE.1
  have hhU : 0 ≤ h ^ 2 * U x₀ ψ := mul_nonneg (sq_nonneg _) hUnn
  have hwnn : ∀ j, 0 ≤ w j := fun j => by
    simp only [w, M4.weightBound]
    exact mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg _) _))
  have hcolw : ∀ k, multiIndexAbs k ≤ topOf F → ∑ x, W x * (A k x x₀ * p x) ≤ w k * U x₀ ψ := by
    intro k hk
    rw [hdisp]
    have hq0 : (0 : ℝ) < ordOf F := by exact_mod_cast hq1.1
    rcases le_or_gt (multiIndexAbs k) (ordOf F) with hle | hgt
    · have h1 := hO.2 Cw hcase F hF G' hG' x₀ ψ hψ k hle
      have hθ : M4.thetaIndex (ordOf F) k = (multiIndexAbs k : ℝ) / ordOf F :=
        min_eq_left ((div_le_one hq0).2 (by exact_mod_cast hle))
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hUnn)
      simp only [w, M4.weightBound, hθ]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg _) _))
    · have hθ : M4.thetaIndex (ordOf F) k = 1 :=
        min_eq_right ((one_le_div hq0).2 (by exact_mod_cast hgt.le))
      refine (htest k hgt.le hk).trans (mul_le_mul_of_nonneg_right ?_ hUnn)
      simp only [w, M4.weightBound, hθ, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hcol6 : ∀ k, multiIndexAbs k ≤ topOf F → ∑ x, W x * (A k x x₀ * p x) ≤ 6 * R ^ 2 * h ^ 2 * U x₀ ψ := by
    intro k hk
    have h56 : 5 * R ^ 2 * (h ^ 2 * U x₀ ψ) ≤ 6 * R ^ 2 * h ^ 2 * U x₀ ψ := by
      have := mul_nonneg (sq_nonneg R) hhU
      nlinarith only [this]
    refine le_trans ?_ h56
    rcases le_or_gt (ordOf F) (multiIndexAbs k) with hge | hlt'
    · rw [hdisp]
      exact (htest k hge hk).trans (le_mul_of_one_le_left hhU (by linarith))
    · obtain ⟨c0, hc0⟩ := hgeo
      have hpure : ∀ i : Fin 3, ∑ x, W x * (A (Pi.single i (ordOf F)) x x₀ * p x) ≤ h ^ 2 * U x₀ ψ := by
        intro i
        have he : multiIndexAbs (Pi.single i (ordOf F)) = ordOf F := by simp [multiIndexAbs]
        rw [hdisp]
        exact htest _ he.ge (he.le.trans hq1.2.1)
      have h0 : ∑ x, W x * p x ≤ R * (2 * R * h ^ 2 * U x₀ ψ) := by
        refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hWR x) (hpnn x)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum hR0.le
      have hpt : ∀ x, W x * (A k x x₀ * p x) ≤
          W x * p x + ∑ i, W x * (A (Pi.single i (ordOf F)) x x₀ * p x) := by
        intro x
        have h1 := weight_le_pure (γf F s) c0 (ordOf F) hc0 k hlt'.le (x.1 - x₀.1)
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hpnn x)) (hWnn x)).trans_eq ?_
        rw [add_mul, one_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      refine (add_le_add h0 (Finset.sum_le_sum fun i _ => hpure i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right hR2 hhU
      push_cast
      nlinarith only [this]
  -- the first leg
  set X : Matrix Λ Λ ℝ := fun x y => (twoRes G' G'ᴴ x y).re with hX
  have hfirst : ∀ y, ∑ x, W x * A k₁ x y * X x y ≤ w k₁ * (g₀ y).im ∧
      ∑ x, W x * A k₁ x y * X x y ≤ 6 * R ^ 2 * h ^ 2 * (g₀ y).im := by
    intro y
    rcases hG' with h1 | h1
    · have h2 := hwj k₁ hk₁ y false
      simp only [Bool.false_eq_true, ite_false] at h2
      simp only [hX, h1]
      exact h2
    · rw [Set.mem_singleton_iff] at h1
      have h2 := hwj k₁ hk₁ y true
      simp only [ite_true] at h2
      have h3 : ∀ x, X x y = (twoRes G Gᴴ y x).re := by
        intro x
        simp only [hX, h1]
        rw [Lib.Resolvent.twoRes_conjTranspose, Lib.Resolvent.twoRes_conjTranspose, Finset.sum_comm]
        simp only [Matrix.conjTranspose_apply, norm_star]
      simp only [h3]
      exact h2
  have ha2 : ∀ y y' : Λ, S y y' ≠ 0 → A k₂ y y' ≤ γ2 := by
    intro y y' hyy
    have hd := Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero y y' hyy
    have hm : (displacementMonomial k₂ (y.1 - y'.1) : ℝ) ^ 2 ≤ 1 := by
      have h1 : ∀ i, ((y.1 - y'.1) i).natAbs ≤ 1 := fun i =>
        (Finset.le_sup (f := fun i => (y.1 i - y'.1 i).natAbs) (Finset.mem_univ i)).trans hd
      have h2 : |(displacementMonomial k₂ (y.1 - y'.1) : ℝ)| ≤ 1 := by
        rw [displacementMonomial, Int.cast_prod, Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        rw [Int.cast_pow, abs_pow]
        refine pow_le_one₀ (abs_nonneg _) ?_
        have h3 : |(y.1 - y'.1) i| ≤ 1 := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast h1 i
        exact_mod_cast h3
      exact (sq_le_one_iff_abs_le_one _).2 h2
    refine (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
    rw [one_div]
  have hγ2 : 0 ≤ γ2 := inv_nonneg.2 (sq_nonneg _)
  have main : ∀ B1 B3 : ℝ, 0 ≤ B1 → (∀ y, ∑ x, W x * A k₁ x y * X x y ≤ B1 * (g₀ y).im) →
      ∑ x, W x * (A k₃ x x₀ * p x) ≤ B3 * U x₀ ψ → Ψ ≤ γ2 * B1 * B3 * U x₀ ψ := by
    intro B1 B3 hB1 h1 h3
    exact sum_bound W (fun y => (g₀ y).im) (fun y' => M3.columnWeight G' x₀ ψ y') S X (A k₁) (A k₂) (A k₃) x₀ γ2 B1 B3
      (U x₀ ψ) hSnn hSsymm hWeq (fun y => (hImg y).1) hpnn (hAnn k₃) (hAnn k₂) ha2 hγ2 hB1 h1 h3
  have h6 : 0 ≤ 6 * R ^ 2 * h ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  exact ⟨main _ _ (hwnn _) (fun y => (hfirst y).1) (hcolw k₃ hk₃), main _ _ h6 (fun y => (hfirst y).2) (hcolw k₃ hk₃),
    main _ _ (hwnn _) (fun y => (hfirst y).1) (hcol6 k₃ hk₃)⟩

end QD.M4PsiClaim
