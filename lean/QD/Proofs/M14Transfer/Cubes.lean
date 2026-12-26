module

public import QD.Proofs.M14Transfer.Linear
public import QD.Defs.M1.Shifted
public import QD.Defs.M10.Coupling
public import QD.Lib.BlockDecay
public import QD.Lib.EntryOpNorm
public import QD.Lib.InputNorm
public import QD.Lib.M6Path
public import QD.Lib.M9FullCore.Coupling
public import QD.Lib.RangeOne
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import QD.Statements.M7.M7aExpConjClaim

/-!
# Lemma 19.9, Step 1: the resolvents of the cube and of the subcube on a fixed support

proof of Lemma 19.9: "On `𝒮` the compressions of `G^sc` and `G^0` differ by less than every fixed inverse power of
`J`." The paper conjugates by an exponential weight and applies `H^Λ_{s_J} - z_*` to a column extended by zero; here the decay of
the resolvent of the subcube is `M7aExpConjClaim`, taken as a hypothesis, and the error is read in the resolvent identity
`G ι - ι G' = -G E G'`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M14Transfer

variable {M : ℕ}

/-- The resolvent identity between a matrix and a smaller one, read on two entries of the smaller index set: if the columns of
`H ι` and `ι H'` agree at the "near" indices and the resolvent of `H'` is small from the other ones to `r`, the resolvents are
close at `(s, r)`. -/
lemma norm_resolvent_sub_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (H : Matrix n n ℂ)
    (H' : Matrix m m ℂ) (e : m → n) (he : Function.Injective e) (z : ℂ) (hu : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hu' : IsUnit (H' - z • (1 : Matrix m m ℂ))) (near : m → Prop)
    (hnear : ∀ q, near q → ∀ t, H (e t) (e q) = H' t q)
    (hout : ∀ q, near q → ∀ p, (∀ t, e t ≠ p) → H p (e q) = 0)
    {a h f : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hf : 0 ≤ f)
    (hG : ∀ i j, ‖(H - z • (1 : Matrix n n ℂ))⁻¹ i j‖ ≤ a) (hH : ∀ i j, ‖H i j‖ ≤ h) (hH' : ∀ i j, ‖H' i j‖ ≤ h)
    (s r : m) (hfar : ∀ q, ¬ near q → ‖(H' - z • (1 : Matrix m m ℂ))⁻¹ q r‖ ≤ f) :
    ‖(H - z • (1 : Matrix n n ℂ))⁻¹ (e s) (e r) - (H' - z • (1 : Matrix m m ℂ))⁻¹ s r‖ ≤
      (Fintype.card m : ℝ) * ((Fintype.card n : ℝ) * (a * (2 * h))) * f := by
  set G := (H - z • (1 : Matrix n n ℂ))⁻¹ with hGdef
  set G' := (H' - z • (1 : Matrix m m ℂ))⁻¹ with hG'def
  set ι : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id e with hι
  set E : Matrix n m ℂ := H * ι - ι * H' with hE
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hdet' := (Matrix.isUnit_iff_isUnit_det _).1 hu'
  have hHι : ∀ p q, (H * ι) p q = H p (e q) := by
    intro p q
    simp [hι, Matrix.mul_apply, Matrix.one_apply]
  have hιH : ∀ p q, (ι * H') p q = ∑ t, if p = e t then H' t q else 0 := by
    intro p q
    simp [hι, Matrix.mul_apply, Matrix.one_apply]
  have hιH1 : ∀ t q, (ι * H') (e t) q = H' t q := by
    intro t q
    rw [hιH]
    simp [he.eq_iff]
  have hEbound : ∀ p q, ‖E p q‖ ≤ 2 * h := by
    intro p q
    have h1 : ‖(ι * H') p q‖ ≤ h := by
      by_cases hp : ∃ t, e t = p
      · obtain ⟨t, rfl⟩ := hp
        rw [hιH1]
        exact hH' _ _
      · rw [hιH, Finset.sum_eq_zero fun t _ => by rw [ite_eq_right fun h' => hp ⟨t, h'.symm⟩], norm_zero]
        exact hh
    rw [hE, Matrix.sub_apply, hHι, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hH _ _) h1)
  have hEnear : ∀ q, near q → ∀ p, E p q = 0 := by
    intro q hq p
    rw [hE, Matrix.sub_apply, hHι]
    by_cases hp : ∃ t, e t = p
    · obtain ⟨t, rfl⟩ := hp
      rw [hιH1, hnear q hq t, sub_self]
    · rw [hout q hq p fun t h' => hp ⟨t, h'⟩, hιH,
        Finset.sum_eq_zero fun t _ => by rw [ite_eq_right fun h' => hp ⟨t, h'.symm⟩], sub_zero]
  have hid : ι * G' - G * ι = G * E * G' := by
    have h1 : E = (H - z • (1 : Matrix n n ℂ)) * ι - ι * (H' - z • (1 : Matrix m m ℂ)) := by
      rw [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      abel
    have h2 : G * ((H - z • (1 : Matrix n n ℂ)) * ι) * G' = ι * G' := by
      rw [← Matrix.mul_assoc G, hGdef, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have h3 : G * (ι * (H' - z • (1 : Matrix m m ℂ))) * G' = G * ι := by
      rw [Matrix.mul_assoc G, Matrix.mul_assoc ι, hG'def, Matrix.mul_nonsing_inv _ hdet', Matrix.mul_one]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, h2, h3]
  have hentry : G (e s) (e r) - G' s r = -((G * E * G') (e s) r) := by
    have h1 : (ι * G') (e s) r = G' s r := by
      simp [hι, Matrix.mul_apply, Matrix.one_apply, he.eq_iff]
    have h2 : (G * ι) (e s) r = G (e s) (e r) := by
      simp [hι, Matrix.mul_apply, Matrix.one_apply]
    rw [← hid, Matrix.sub_apply, h1, h2, neg_sub]
  have hterm : ∀ q, ‖(G * E) (e s) q * G' q r‖ ≤ ((Fintype.card n : ℝ) * (a * (2 * h))) * f := by
    intro q
    have h0 : 0 ≤ (Fintype.card n : ℝ) * (a * (2 * h)) := by positivity
    by_cases hq : near q
    · have : (G * E) (e s) q = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun p _ => by rw [hEnear q hq p, mul_zero]
      rw [this, zero_mul, norm_zero]
      exact mul_nonneg h0 hf
    · rw [norm_mul]
      refine mul_le_mul ?_ (hfar q hq) (norm_nonneg _) h0
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => a * (2 * h)) fun p _ => ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul (hG _ _) (hEbound _ _) (norm_nonneg _) ha
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hentry, norm_neg, Matrix.mul_apply, mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ((Fintype.card n : ℝ) * (a * (2 * h))) * f)
    fun q _ => hterm q).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Centred cubes -/

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : (x i - y i).natAbs ≤ supDist x y :=
  Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)

/-- A cube centred within one site of `x₀` contains every site at distance at most `(n - 3)/2` from `x₀`. -/
lemma mem_of_centred {x₀ x : Site} {n : ℕ} {Λ : Finset Site} (h : IsCubeCenteredNear x₀ n Λ)
    (hx : 2 * supDist x x₀ + 3 ≤ n) : x ∈ Λ := by
  obtain ⟨a, rfl, ha⟩ := h
  have key : ∀ i, a i + 1 ≤ x i ∧ x i ≤ a i + n := by
    intro i
    have h1 := natAbs_le_supDist x x₀ i
    have h2 := abs_le.1 (ha i)
    have h3 : 2 * |x i - x₀ i| + 3 ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      omega
    have h4 : 2 * |((x i : ℝ) - x₀ i)| + 3 ≤ (n : ℝ) := by exact_mod_cast h3
    have h5 := abs_le.1 (le_refl |((x i : ℝ) - x₀ i)|)
    constructor
    · have : (a i : ℝ) + 1 ≤ x i := by linarith [h2.2, h5.1]
      exact_mod_cast this
    · have : (x i : ℝ) ≤ a i + n := by linarith [h2.1, h5.2]
      exact_mod_cast this
  exact Finset.mem_Icc.2 ⟨fun i => (key i).1, fun i => (key i).2⟩

/-! ### The cubes -/

lemma isHermitian_hermitianBM {Λ : Finset (Fin 3 → ℤ)} {Ω : Type*} (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : (hermitianBM S W s ω).IsHermitian := by
  rw [QD.Lib.M6Path.hermitianBM_eq_input]
  exact QD.Lib.M6Path.isHermitian_input _ _

lemma norm_entry_le_of_block {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix (σ × Fin M) (σ × Fin M) ℂ) {β : ℝ}
    (h : ∀ x y, matOpNorm (block A x y) ≤ β) (i j : σ × Fin M) : ‖A i j‖ ≤ β :=
  (QD.Lib.EntryOpNorm.norm_entry_le (block A i.1 j.1) i.2 j.2).trans (h _ _)

/-- A range-one Hermitian matrix with blocks at most `β`: the blocks of its resolvent decay at the rate `1/(1 + 27 β/Im z)`. -/
lemma block_resolvent_decay (hExp : QD.M7aExpConjClaim.Stmt) :
    ∃ cE : ℝ, 0 < cE ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → IsRangeOne H → ∀ (z : ℂ), 0 < z.im → ∀ β : ℝ, 0 ≤ β →
    (∀ x y, matOpNorm (block H x y) ≤ β) → ∀ x y : Λ,
      matOpNorm (block (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y) ≤
        2 * z.im⁻¹ * Real.exp (-(cE * supDist x.1 y.1) / (1 + 27 * β * z.im⁻¹)) := by
  obtain ⟨cE, hcE, hE⟩ := hExp
  refine ⟨cE, hcE, fun Λ M H hH hr z hz β hβ hb x y => ?_⟩
  have e : shiftedResolvent H (0 : Matrix Λ Λ ℝ) 1 z 0 = (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ := by
    rw [shiftedResolvent, shiftedArg, sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
  have e' : shiftedArg H (0 : Matrix Λ Λ ℝ) 1 z 0 = H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    rw [shiftedArg, sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
  have hu : IsUnit (shiftedArg H (0 : Matrix Λ Λ ℝ) 1 z 0) := by
    rw [e']
    exact QD.Lib.HermitianResolvent.isUnit_sub_smul_one hH hz.ne'
  set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0 with hZ
  have hZr : IsRangeOne Z := by
    intro u v huv hnb
    ext i j
    have := congrFun (congrFun (hr u v huv hnb) i) j
    change H (u, i) (v, j) - (if u = v then H (u, i) (v, j) else 0) = 0
    rw [ite_eq_right huv, sub_zero]
    exact this
  have hZb : ∀ u v, matOpNorm (block Z u v) ≤ β := by
    intro u v
    by_cases huv : u = v
    · have : block Z u v = 0 := by
        ext i j
        change H (u, i) (v, j) - (if u = v then H (u, i) (v, j) else 0) = 0
        rw [ite_eq_left huv, sub_self]
      rw [this, matOpNorm, map_zero, norm_zero]
      exact hβ
    · have : block Z u v = block H u v := by
        ext i j
        change H (u, i) (v, j) - (if u = v then H (u, i) (v, j) else 0) = H (u, i) (v, j)
        rw [ite_eq_right huv, sub_zero]
      rw [this]
      exact hb u v
  have hres : ‖shiftedResolvent H (0 : Matrix Λ Λ ℝ) 1 z 0‖ ≤ z.im⁻¹ := by
    rw [e]
    have h := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hH hz.ne'
    rwa [abs_of_pos hz] at h
  have h := QD.Lib.BlockDecay.exp_block_le hE hr 0 1 z 0 hu (b₁ := 27 * β) (by positivity) (inv_pos.2 hz)
    (QD.Lib.InputNorm.matOpNorm_le_of_rangeOne hZr hβ hZb) hres x y
  rw [e] at h
  exact h

/-- **Step 1** (proof of Lemma 19.9): on the fixed support, the resolvents of the cube and of the subcube at the same time
differ by an
exponentially small amount. -/
lemma cube_compare (hExp : QD.M7aExpConjClaim.Stmt) :
    ∃ cE : ℝ, 0 < cE ∧ ∀ (M : ℕ) (c : Cond) (Ω : Type) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) (x₀ : Site) (Λ Λ' : Finset Site) (n' : ℕ) (hsub : Λ' ⊆ Λ), IsCubeCenteredNear x₀ n' Λ' →
    ∀ (z : ℂ), 0 < z.im → ∀ β : ℝ, 0 ≤ β →
    (∀ x y, matOpNorm (block (hermitianBM (walkMatrix c Λ) W s ω) x y) ≤ β) →
    (∀ x y, matOpNorm (block (hermitianBM (walkMatrix c Λ') W s ω) x y) ≤ β) →
    ∀ L : ℕ, 4 * L + 20 ≤ n' → ∀ p r : Λ' × Fin M, supDist r.1.1 x₀ ≤ L →
      ‖(hermitianBM (walkMatrix c Λ) W s ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            (QD.Lib.M9FullCore.embS hsub p.1, p.2) (QD.Lib.M9FullCore.embS hsub r.1, r.2) -
          (hermitianBM (walkMatrix c Λ') W s ω - z • (1 : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ))⁻¹ p r‖ ≤
        ((Λ'.card : ℝ) * M) * (((Λ.card : ℝ) * M) * (z.im⁻¹ * (2 * β))) *
          (2 * z.im⁻¹ * Real.exp (-(cE * ((n' : ℝ) / 4 - L - 1)) / (1 + 27 * β * z.im⁻¹))) := by
  obtain ⟨cE, hcE, hdec⟩ := block_resolvent_decay hExp
  refine ⟨cE, hcE, fun M c Ω W s ω x₀ Λ Λ' n' hsub hΛ' z hz β hβ hb hb' L hL p r hr => ?_⟩
  set H := hermitianBM (walkMatrix c Λ) W s ω with hH
  set H' := hermitianBM (walkMatrix c Λ') W s ω with hH'
  have hHh : H.IsHermitian := isHermitian_hermitianBM _ _ _ _
  have hH'h : H'.IsHermitian := isHermitian_hermitianBM _ _ _ _
  have hH'r : IsRangeOne H' := by
    rw [hH', QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  set e : Λ' × Fin M → Λ × Fin M := fun q => (QD.Lib.M9FullCore.embS hsub q.1, q.2) with he
  have heinj : Function.Injective e := by
    intro a b hab
    have h1 := Prod.ext_iff.1 hab
    exact Prod.ext (QD.Lib.M9FullCore.embS_injective hsub h1.1) h1.2
  have hnear : ∀ q : Λ' × Fin M, 4 * supDist q.1.1 x₀ ≤ n' →
      ∀ y ∈ Λ, supDist q.1.1 y ≤ 1 → y ∈ Λ' := by
    intro q hq y _ hy
    refine mem_of_centred hΛ' ?_
    have h1 := QD.Lib.Walk.supDist_triangle y q.1.1 x₀
    rw [QD.Lib.SupDist.supDist_comm y q.1.1] at h1
    omega
  have hrow := fun (q : Λ' × Fin M) (hq : 4 * supDist q.1.1 x₀ ≤ n') (y : Λ) (b : Fin M) =>
    QD.Lib.M9FullCore.hermitianBM_row hsub c W s ω q.1 (hnear q hq) y q.2 b
  have hfull := norm_resolvent_sub_le H H' e heinj z
    (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hHh hz.ne')
    (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hH'h hz.ne') (fun q => 4 * supDist q.1.1 x₀ ≤ n')
    (fun q hq t => by
      have h := (hrow q hq (QD.Lib.M9FullCore.embS hsub t.1) t.2).2 t.1.2
      rw [← hHh.apply, ← hH'h.apply t q]
      exact congrArg star h)
    (fun q hq a ha => by
      have hnot : a.1.1 ∉ Λ' := fun h => ha (⟨a.1.1, h⟩, a.2) rfl
      rw [← hHh.apply]
      have h := (hrow q hq a.1 a.2).1 hnot
      exact (congrArg star h).trans (star_zero _))
    (a := z.im⁻¹) (h := β) (f := 2 * z.im⁻¹ * Real.exp (-(cE * ((n' : ℝ) / 4 - L - 1)) / (1 + 27 * β * z.im⁻¹)))
    (inv_nonneg.2 hz.le) hβ (by have := inv_pos.2 hz; positivity)
    (fun i j => by
      refine (QD.Lib.EntryOpNorm.norm_entry_le _ i j).trans ?_
      have h := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hHh hz.ne'
      rwa [abs_of_pos hz] at h)
    (norm_entry_le_of_block H hb) (norm_entry_le_of_block H' hb') p r (fun q hq => by
      refine (QD.Lib.EntryOpNorm.norm_entry_le
        (block (H' - z • (1 : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ))⁻¹ q.1 r.1) q.2 r.2).trans ?_
      refine (hdec Λ' M H' hH'h hH'r z hz β hβ hb' q.1 r.1).trans ?_
      have hzi := inv_pos.2 hz
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      refine div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hcE.le)) (by positivity)
      have h1 := QD.Lib.Walk.supDist_triangle q.1.1 r.1.1 x₀
      have h2 : n' ≤ 4 * (supDist q.1.1 r.1.1 + L) + 4 := by omega
      have h3 : (n' : ℝ) ≤ 4 * ((supDist q.1.1 r.1.1 : ℝ) + L) + 4 := by exact_mod_cast h2
      linarith)
  refine hfull.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
  push_cast
  ring

end QD.M14Transfer
