module

public import QD.Statements.M11.CommutatorClaim
public import QD.Statements.M11.EllipticClaim
public import QD.Lib.AdmissibleLength
public import QD.Lib.HomogStat
public import QD.Proofs.CommutatorClaim.Cells

/-!
# Proof of the claim `CommutatorClaim` (§16.7, (16.32))

The range and the bounds (16.18) of `B_J` are read from `EllipticClaim`; the quadratic form of `B_J` is the kernel form of
its matrix entries on finitely supported fields, so the rows are bounded from `ℓ²` to `ℓ²` by `2`. The commutator bound then is
the decomposition into cubes of side `⌈J^{101}⌉` of the paper (`QD.CommutatorClaim.sum_comm_le`), and `|Q⁺| ≤ 41³|Q|`.
-/

public section

open QD.Lib.StatLattice QD.Lib.HomogStat

namespace QD.CommutatorClaim

variable {M : ℕ} {sol : UpperSolMap M} {E J cstar ε : ℝ} {ω : Input M} {N : ℕ} {S : Finset Site}

/-- The rows of `B_J` on the fields vanishing off `S` have norm at most `2`. -/
private lemma rows_bound (hω : SampleOK sol E J N cstar ε ω) {D : Finset Site} (hD : D ⊆ S) {u : EdgeScalarField Site}
    (hu : Supp S u) :
    ∑ x ∈ D, ∑ a, (∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * u y b) ^ 2 ≤ 4 * ∑ y ∈ S, ∑ b, u y b ^ 2 := by
  set w : EdgeScalarField Site := fun x a =>
    if x ∈ D then ∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * u y b else 0 with hw
  have hwS : Supp S w := fun x hx a => ite_eq_right fun h => hx (hD h)
  have hnw : ns S w = ∑ x ∈ D, ∑ a, (∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * u y b) ^ 2 := by
    unfold ns
    rw [← Finset.sum_subset hD fun x _ hx => by simp [hw, hx]]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => by simp [hw, hx, sq]
  have hk : kform sol E J ω S w u = ns S w := by
    unfold kform idx ns
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    have e : ∑ j ∈ S ×ˢ Finset.univ, w x a * statKernel sol E J ω x a j.1 j.2 * u j.1 j.2 =
        w x a * ∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * u y b := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
    rw [e]
    by_cases hx : x ∈ D
    · simp [hw, hx]
    · simp [hw, hx]
  have h := (le_abs_self _).trans (kform_abs_le hω hwS hu (t := 1 / 2) (by norm_num))
  rw [hk] at h
  have hu2 : ns S u = ∑ y ∈ S, ∑ b, u y b ^ 2 :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => (sq _).symm
  rw [← hnw, ← hu2]
  linarith only [h]

/-- The rows of `B_J` at a site whose range lies in `S` are finite sums over `S`. -/
private lemma apply_eq_sum {x : Site} (h : ∀ a y b, y ∉ S → statKernel sol E J ω x a y b = 0) (q : EdgeScalarField Site)
    (a : Option (Fin 3)) :
    statApplyLattice sol E J ω q x a = ∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * q y b :=
  finsum_eq_sum_of_support_subset _ fun y hy => by
    by_contra hyS
    exact hy (Finset.sum_eq_zero fun b _ => by rw [h a y b hyS, zero_mul])

/-- The enlargement of a box with sides at least `R/2` by `10R` has at most `41³` times its volume. -/
private lemma card_enlarged_le {qlo qhi : Site} {R : ℕ} (h : ∀ i, (R : ℤ) ≤ 2 * (qhi i - qlo i + 1)) :
    (box (fun i => qlo i - 10 * (R : ℤ)) (fun i => qhi i + 10 * R)).card ≤ 41 ^ 3 * (box qlo qhi).card := by
  unfold box
  simp only [Pi.card_Icc, Int.card_Icc]
  have e : (41 : ℕ) ^ 3 = ∏ _i : Fin 3, 41 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  have := h i
  omega

/-- The final passage from the sums to the box averages. -/
private lemma rms_le {A V W G P C : ℝ} (hV : 0 < V) (hW : 0 < W) (hVW : W ≤ 68921 * V) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hA : A ≤ G * P) (hG : 0 ≤ G) (hGC : 68921 * G ≤ C ^ 2) : √(V⁻¹ * A) ≤ C * √(W⁻¹ * P) := by
  have e : C * √(W⁻¹ * P) = √(C ^ 2 * (W⁻¹ * P)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  have h1 : V⁻¹ ≤ 68921 * W⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hW, inv_mul_le_iff₀ hV, mul_comm V]
    exact hVW
  calc V⁻¹ * A ≤ V⁻¹ * (G * P) := mul_le_mul_of_nonneg_left hA (inv_nonneg.2 hV.le)
    _ ≤ 68921 * W⁻¹ * (G * P) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hG hP)
    _ = 68921 * G * (W⁻¹ * P) := by ring
    _ ≤ C ^ 2 * (W⁻¹ * P) := mul_le_mul_of_nonneg_right hGC (mul_nonneg (inv_nonneg.2 hW.le) hP)

/-- The commutator bound at one sample with the facts of `EllipticClaim`, with the constant `2¹⁷`.
-/
private lemma comm_bound (hJ : 1 ≤ J) (hω : SampleOK sol E J ⌈J ^ (101 : ℝ)⌉₊ cstar ε ω)
    (hrange : ∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0) {qlo qhi : Site}
    (hbox : IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi)) (Y : Site → ℝ) (K : ℝ)
    (hY : ∀ x ∈ box (fun i => qlo i - 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)) (fun i => qhi i + 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)),
      ∀ y ∈ box (fun i => qlo i - 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)) (fun i => qhi i + 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)),
        |Y x - Y y| ≤ K * Site.norm (x - y)) (q : EdgeScalarField Site) :
    boxRms (box qlo qhi) (fun x c => statApplyLattice sol E J ω (fun y c' => Y y * q y c') x c -
        Y x * statApplyLattice sol E J ω q x c) ≤
      2 ^ 17 * J ^ (101 : ℝ) * K *
        boxRms (box (fun i => qlo i - 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)) (fun i => qhi i + 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)))
          q := by
  set R := ⌈J ^ (101 : ℝ)⌉₊ with hRdef
  set S := box (fun i => qlo i - 10 * (R : ℤ)) (fun i => qhi i + 10 * (R : ℤ)) with hS
  have hJ101 : 1 ≤ J ^ (101 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hR : 0 < R := Nat.ceil_pos.2 (zero_lt_one.trans_le hJ101)
  have hR2 : (R : ℝ) ≤ 2 * J ^ (101 : ℝ) := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hJ101)
    rw [← hRdef] at h
    linarith only [h, hJ101]
  -- the sides of `Q`
  obtain ⟨lo, hi, hle, heq, hside⟩ := hbox
  have hsides : ∀ i, J ^ (150 : ℝ) ≤ ((qhi i - qlo i + 1 : ℤ) : ℝ) ∧ qlo i ≤ qhi i := by
    have hlo : lo ∈ box qlo qhi := by
      rw [heq]
      exact Finset.left_mem_Icc.2 hle
    have hhi : hi ∈ box qlo qhi := by
      rw [heq]
      exact Finset.right_mem_Icc.2 hle
    unfold box at hlo hhi heq
    rw [Finset.mem_Icc] at hlo hhi
    have hq : qlo ≤ qhi := hlo.1.trans hlo.2
    have h1 : qlo ∈ Finset.Icc lo hi := heq ▸ Finset.left_mem_Icc.2 hq
    have h2 : qhi ∈ Finset.Icc lo hi := heq ▸ Finset.right_mem_Icc.2 hq
    rw [Finset.mem_Icc] at h1 h2
    intro i
    have e1 : lo = qlo := le_antisymm h1.1 hlo.1
    have e2 : hi = qhi := le_antisymm hhi.2 h2.2
    refine ⟨?_, hq i⟩
    have h := hside i
    rwa [e1, e2] at h
  have hRside : ∀ i, (R : ℤ) ≤ 2 * (qhi i - qlo i + 1) := by
    intro i
    have h1 : J ^ (101 : ℝ) ≤ J ^ (150 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
    have h2 : J ^ (101 : ℝ) ≤ ((qhi i - qlo i + 1 : ℤ) : ℝ) := h1.trans (hsides i).1
    have h3 : R ≤ (qhi i - qlo i + 1).toNat := by
      refine Nat.ceil_le.2 (h2.trans_eq ?_)
      have := (hsides i).2
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have := (hsides i).2
    omega
  have hQne : (box qlo qhi).Nonempty := ⟨qlo, Finset.left_mem_Icc.2 fun i => (hsides i).2⟩
  have hQS : box qlo qhi ⊆ S := Finset.Icc_subset_Icc (fun i => by dsimp only; omega) (fun i => by dsimp only; omega)
  have hmemS : ∀ y : Site, (∀ i, qlo i - 10 * (R : ℤ) ≤ y i ∧ y i ≤ qhi i + 10 * R) → y ∈ S := fun y h =>
    Finset.mem_Icc.2 ⟨fun i => (h i).1, fun i => (h i).2⟩
  -- the Lipschitz constant is nonnegative
  have hK : 0 ≤ K := by
    have h1 : qlo ∈ S := hQS (Finset.left_mem_Icc.2 fun i => (hsides i).2)
    have h2 : qlo - coordVec 0 ∈ S := by
      refine hmemS _ fun i => ?_
      have h0 : 0 ≤ coordVec 0 i ∧ coordVec 0 i ≤ 1 := by
        unfold coordVec
        rw [Pi.single_apply]
        split_ifs <;> omega
      have := (hsides i).2
      rw [Pi.sub_apply]
      omega
    have h := (abs_nonneg _).trans (hY _ h1 _ h2)
    rw [sub_sub_cancel] at h
    have hn : 0 < Site.norm (coordVec 0) := by
      refine norm_pos_iff.2 fun hc => ?_
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
      simp [Site.toE, coordVec] at this
    exact nonneg_of_mul_nonneg_left h hn
  have hker : ∀ x a y b, (∃ i, (R : ℤ) < |x i - y i|) → statKernel sol E J ω x a y b = 0 := by
    rintro x a y b ⟨i, hi⟩
    have hceil : J ^ (101 : ℝ) ≤ (R : ℝ) := by
      rw [hRdef]
      exact Nat.le_ceil _
    refine hrange x a y b (hceil.trans_lt ?_)
    have h1 : (x i - y i).natAbs ≤ supDist x y := Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs] at hi
    exact_mod_cast (Int.ofNat_lt.1 hi).trans_le h1
  have hrow : ∀ x ∈ box qlo qhi, ∀ a y b, y ∉ S → statKernel sol E J ω x a y b = 0 := by
    intro x hx a y b hy
    refine hker x a y b ?_
    by_contra hc
    push Not at hc
    refine hy (hmemS y fun i => ?_)
    have h1 := abs_le.1 (hc i)
    have h2 : qlo i ≤ x i := (Finset.mem_Icc.1 hx).1 i
    have h3 : x i ≤ qhi i := (Finset.mem_Icc.1 hx).2 i
    omega
  have hsum := sum_comm_le (K := statKernel sol E J ω) (p := q) (S := S) (qlo := qlo) (qhi := qhi) hR hker hS
    (fun D hD u hu => rows_bound hω hD hu) hK hY
  have hcomm : ∑ x ∈ box qlo qhi, ∑ c, (statApplyLattice sol E J ω (fun y c' => Y y * q y c') x c -
        Y x * statApplyLattice sol E J ω q x c) ^ 2 =
      ∑ x ∈ box qlo qhi, ∑ a, (∑ y ∈ S, ∑ b, statKernel sol E J ω x a y b * ((Y y - Y x) * q y b)) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
    rw [apply_eq_sum (hrow x hx), apply_eq_sum (hrow x hx), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg (· ^ 2) (Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold boxRms
  rw [hcomm]
  refine rms_le (Nat.cast_pos.2 hQne.card_pos) (Nat.cast_pos.2 (hQne.mono hQS).card_pos) ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hJ101)) hK) hsum (by positivity) ?_
  · exact_mod_cast card_enlarged_le hRside
  · have h : (R : ℝ) ^ 2 ≤ (2 * J ^ (101 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR2 2
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg K)
    have h0 := mul_nonneg (sq_nonneg K) (sq_nonneg (J ^ (101 : ℝ)))
    have e : (2 ^ 17 * J ^ (101 : ℝ) * K) ^ 2 = 17179869184 * (K ^ 2 * (J ^ (101 : ℝ)) ^ 2) := by ring
    rw [e]
    linarith only [h', h0]

/-- **Claim `CommutatorClaim`**. -/
theorem proof : QD.EllipticClaim.Stmt → QD.CommutatorClaim.Stmt := by
  intro hE cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨Cpr₀, Cbulk₀, hE⟩ := hE cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, hE⟩ := hE Cpr₀ Cbulk₀ le_rfl le_rfl
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨CG₀, hE⟩ := hE p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  obtain ⟨CE, M₀, hE⟩ := hE CG₀ le_rfl
  refine ⟨2 ^ 17, M₀, fun M hM E hEI j => ?_⟩
  intro J sol hsol ω hlow hdeg qlo qhi hbox L Q Qp Y K hY q
  obtain ⟨hb, he, hsy, hra, -, htr⟩ := (hE M hM E hEI j).1 sol hsol ω hlow hdeg
  have hEA : EllipticAt sol E J cstar (CE * (M : ℝ) ^ (-(0.389 : ℝ))) ω :=
    ⟨hb, he, hsy, hra, fun z x => (htr z x).1⟩
  exact comm_bound (QD.Lib.AdmissibleLength.one_le_lengthJ hp M j) (sampleOK_of hEA (Nat.le_ceil _) hc0.le) hra hbox Y K hY q

end QD.CommutatorClaim
