module

public import QD.Defs.M10.Coupling
public import QD.Defs.Model.Semicircle
public import QD.Lib.PersistShared
public import QD.Lib.CubeEntries
public import QD.Lib.ExtendCubeMem

/-!
# Proposition 15.1, Step 3: cutting a cube

Paper : the resolvent identity `G^∞ι - ιG_1 = -G^∞(Hι - ιH^Λ)G_1`; the middle factor reads only
the values on the sites with a neighbour outside `Λ` and has norm at most `C b_n`. Deterministic in the matrices.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PCut

open QD.Lib.CubeEntries QD.Lib.ExtendCube QD.Lib.ExtendCubeMem QD.Lib.LatticeSelfAdjoint

variable {M : ℕ} {Λ : Finset Site}

/-- The amplitudes of `f` at the orbitals of the site `x`. -/
def fib {σ : Type*} (f : σ × Fin M → ℂ) (x : σ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun o => f (x, o)

lemma norm_sq_fib {σ : Type*} (f : σ × Fin M → ℂ) (x : σ) : ‖fib f x‖ ^ 2 = ∑ o, ‖f (x, o)‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

lemma norm_mulVec_le (A : Matrix (Fin M) (Fin M) ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ matOpNorm A * ‖v‖ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v

/-- A matrix applied to a vector, fibre by fibre. -/
lemma fib_sum {σ : Type*} (s : Finset σ) (A : Site × Fin M → σ × Fin M → ℂ) (w : σ × Fin M → ℂ) (y : Site) :
    fib (fun a => ∑ q ∈ s ×ˢ Finset.univ, A a q * w q) y =
      ∑ x ∈ s, Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun o o' => A (y, o) (x, o')) (fib w x) := by
  refine PiLp.ext fun o => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [fib, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_product _ _ _

/-- The block form of the middle factor: it reads the sites of `edge Λ` and costs at most `54 b`. -/
lemma norm_sq_le_of_edge (e : Hil M) (w : Λ × Fin M → ℂ) (E : Site → Λ → Matrix (Fin M) (Fin M) ℂ) {b : ℝ}
    (hE : ∀ y, ∀ x ∈ edge Λ, matOpNorm (E y x) ≤ 2 * b)
    (he : ∀ y, fib e y =
      ∑ x ∈ (edge Λ).filter (fun x => y ∈ near x.1), Matrix.toEuclideanCLM (𝕜 := ℂ) (E y x) (fib w x)) :
    ‖e‖ ^ 2 ≤ (54 * b) ^ 2 * ∑ x ∈ edge Λ, ‖fib w x‖ ^ 2 := by
  set G := (edge Λ).biUnion fun x => near x.1 with hG
  have hsupp : e = vec (G ×ˢ Finset.univ) e := by
    refine lp.ext (funext fun a => ?_)
    rw [vec_apply]
    split_ifs with h
    · rfl
    have h1 : (edge Λ).filter (fun x => a.1 ∈ near x.1) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x hx hn => h ?_
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨x, hx, hn⟩, Finset.mem_univ _⟩
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin M) => v a.2) (he a.1)
    simp only [h1, Finset.sum_empty] at h2
    exact h2
  have hnorm : ‖e‖ ^ 2 = ∑ y ∈ G, ‖fib e y‖ ^ 2 := by
    conv_lhs => rw [hsupp, norm_sq_vec, Finset.sum_product]
    exact Finset.sum_congr rfl fun y _ => (norm_sq_fib _ _).symm
  have hcard : ∀ y, ((edge Λ).filter fun x => y ∈ near x.1).card ≤ 27 := fun y => by
    rw [← card_near y]
    exact Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => near_comm.1 (Finset.mem_filter.1 hx).2)
      Subtype.val_injective.injOn
  have h1 : ∀ y, ‖fib e y‖ ^ 2 ≤
      27 * ((2 * b) ^ 2 * ∑ x ∈ (edge Λ).filter (fun x => y ∈ near x.1), ‖fib w x‖ ^ 2) := by
    intro y
    set F := (edge Λ).filter (fun x => y ∈ near x.1) with hF
    have h2 : ‖fib e y‖ ≤ ∑ x ∈ F, 2 * b * ‖fib w x‖ := by
      rw [he y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (hE y x (Finset.mem_filter.1 hx).1)
        (norm_nonneg _))
    have h3 := sq_sum_le_card_mul_sum_sq (s := F) (f := fun x => 2 * b * ‖fib w x‖)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans ?_)
    rw [Finset.mul_sum (s := F) (a := (2 * b) ^ 2)]
    simp_rw [mul_pow (2 * b)]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard y) (Finset.sum_nonneg fun x _ => by positivity)
  have h4 : ∑ y ∈ G, ∑ x ∈ (edge Λ).filter (fun x => y ∈ near x.1), ‖fib w x‖ ^ 2 ≤
      27 * ∑ x ∈ edge Λ, ‖fib w x‖ ^ 2 := by
    rw [Finset.sum_comm' (t' := edge Λ) (s' := fun x => near x.1), Finset.mul_sum]
    · refine Finset.sum_le_sum fun x _ => le_of_eq ?_
      rw [Finset.sum_const, card_near, nsmul_eq_mul]
      norm_num
    · intro y x
      simp only [Finset.mem_filter, hG, Finset.mem_biUnion]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨⟨x, h.2, h.1⟩, h.2, h.1⟩⟩
  rw [hnorm]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The finite resolvent applied to `ψ` is small on the edge when `ψ` sits far from the complement. -/
lemma sum_edge_le {n : ℕ} (hΛ : IsCubeOfSide Λ n) (Rm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Hil M) {K R : ℝ}
    (hψ : ∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ))
    (hK : ∀ x y : Λ, x ∈ edge Λ → (∀ y' : Site, y' ∉ Λ → R ≤ (supDist y.1 y' : ℝ)) → matOpNorm (block Rm x y) ≤ K) :
    ∑ x ∈ edge Λ, ‖fib (Rm *ᵥ restrictToCube Λ ψ) x‖ ^ 2 ≤ (K * (n : ℝ) ^ 3 * ‖ψ‖) ^ 2 := by
  set g := restrictToCube Λ ψ with hg
  have hcard : (Finset.univ : Finset Λ).card = n ^ 3 := by
    rw [Finset.card_univ, Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ]
  have hsum : ∑ y : Λ, ‖fib g y‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ψ (Λ ×ˢ (Finset.univ : Finset (Fin M)))
    norm_num at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_product, ← Finset.sum_coe_sort Λ]
    exact Finset.sum_congr rfl fun y _ => norm_sq_fib _ _
  have hS : (∑ y : Λ, ‖fib g y‖) ^ 2 ≤ (n : ℝ) ^ 3 * ‖ψ‖ ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y => ‖fib g y‖)).trans ?_
    rw [hcard]
    push_cast
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hx : ∀ x ∈ edge Λ, ‖fib (Rm *ᵥ g) x‖ ≤ K * ∑ y : Λ, ‖fib g y‖ := by
    intro x hx
    have h1 : fib (Rm *ᵥ g) x = ∑ y : Λ, Matrix.toEuclideanCLM (𝕜 := ℂ) (block Rm x y) (fib g y) := by
      refine PiLp.ext fun o => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [fib, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, block]
      exact Fintype.sum_prod_type _
    rw [h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (norm_mulVec_le _ _).trans ?_
    by_cases hy : fib g y = 0
    · rw [hy, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right (hK x y hx ?_) (norm_nonneg _)
    have : ∃ o, ψ (y.1, o) ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (PiLp.ext fun o => h o)
    obtain ⟨o, ho⟩ := this
    exact (hψ _ ho).2
  have h2 : ∀ x ∈ edge Λ, ‖fib (Rm *ᵥ g) x‖ ^ 2 ≤ K ^ 2 * ((n : ℝ) ^ 3 * ‖ψ‖ ^ 2) := by
    intro x hx'
    refine (pow_le_pow_left₀ (norm_nonneg _) (hx x hx') 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((edge Λ).card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have := (Finset.card_le_univ (edge Λ)).trans_eq (Finset.card_univ.symm.trans hcard)
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Cutting a cube**, for one bounded left inverse `T` of `H - z` and one right inverse `Rm` of `H^Λ - z`. -/
lemma cut_estimate {n : ℕ} (hΛ : IsCubeOfSide Λ n) (H : Mat M)
    (h0 : ∀ a b : Site × Fin M, b.1 ∉ near a.1 → H a b = 0) (H1 Rm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ)
    (hR : (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * Rm = 1) (T : Hil M →L[ℂ] Hil M)
    (hT : ∀ v : (hamOp H).domain, T (hamOp H v - z • (v : Hil M)) = v)
    (hoff : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → H1 p q = H (p.1.1, p.2) (q.1.1, q.2))
    (hin : ∀ p q : Λ × Fin M, p.1 = q.1 → p.1 ∉ edge Λ → H1 p q = H (p.1.1, p.2) (q.1.1, q.2))
    {b : ℝ} (hb : 0 ≤ b)
    (hbH : ∀ x y : Site, y ∈ Λ → matOpNorm (Matrix.of fun o o' => H (x, o) (y, o')) ≤ b)
    (hbH1 : ∀ x y : Λ, matOpNorm (block H1 x y) ≤ b)
    (ψ : Hil M) {K R : ℝ} (hK0 : 0 ≤ K)
    (hψ : ∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ))
    (hK : ∀ x y : Λ, x ∈ edge Λ → (∀ y' : Site, y' ∉ Λ → R ≤ (supDist y.1 y' : ℝ)) → matOpNorm (block Rm x y) ≤ K) :
    ‖T ψ - extendCubeVec (Rm *ᵥ restrictToCube Λ ψ)‖ ≤ ‖T‖ * (54 * b * (K * (n : ℝ) ^ 3 * ‖ψ‖)) := by
  set w := Rm *ᵥ restrictToCube Λ ψ with hw
  set v : (hamOp H).domain := ⟨extendCubeVec w, extendCubeVec_mem w⟩ with hv
  set e : Hil M := hamOp H v - z • (v : Hil M) - ψ with he
  have hTe : T ψ - extendCubeVec w = -(T e) := by
    have h1 := hT v
    have h2 : hamOp H v - z • (v : Hil M) = ψ + e := by
      rw [he]
      abel
    rw [h2, map_add] at h1
    change T ψ - (v : Hil M) = -(T e)
    rw [← h1]
    abel
  set E : Site × Fin M → Λ × Fin M → ℂ := fun a q =>
    H a (q.1.1, q.2) - if h : a.1 ∈ Λ then H1 (⟨a.1, h⟩, a.2) q else 0 with hE
  have hv0 : ∀ a : Site × Fin M, a ∉ Λ ×ˢ (Finset.univ : Finset (Fin M)) → (v : Hil M) a = 0 := fun a ha => by
    change extendCubeVec w a = 0
    rw [extendCubeVec_apply, dite_eq_right]
    exact fun k => ha (Finset.mem_product.2 ⟨k, Finset.mem_univ _⟩)
  have hAv : ∀ a, hamOp H v a = ∑ q : Λ × Fin M, H a (q.1.1, q.2) * w q := by
    intro a
    rw [hamOp_apply h0 v _ hv0, Finset.sum_product, Fintype.sum_prod_type, ← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
    change H a (x.1, o) * extendCubeVec w (x.1, o) = _
    rw [extendCubeVec_apply, dite_eq_left x.2]
  have hres : (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) *ᵥ w = restrictToCube Λ ψ := by
    rw [hw, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hea : ∀ a, e a = ∑ q : Λ × Fin M, E a q * w q := by
    intro a
    have h1 : e a = hamOp H v a - z * extendCubeVec w a - ψ a := rfl
    rw [h1, hAv, extendCubeVec_apply]
    simp only [hE, sub_mul, Finset.sum_sub_distrib]
    by_cases ha : a.1 ∈ Λ
    · have h2 := congrFun hres (⟨a.1, ha⟩, a.2)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
      change (H1 *ᵥ w) (⟨a.1, ha⟩, a.2) - z * w (⟨a.1, ha⟩, a.2) = ψ a at h2
      simp only [dite_eq_left ha, ← h2, Matrix.mulVec, dotProduct]
      ring
    · have h2 : ψ a = 0 := by
        by_contra h
        exact ha (hψ a h).1
      simp only [dite_eq_right ha, h2, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  have hE0 : ∀ a q, E a q ≠ 0 → q.1 ∈ edge Λ ∧ a.1 ∈ near q.1.1 := by
    intro a q hne
    by_cases ha : a.1 ∈ Λ
    · simp only [hE, dite_eq_left ha] at hne
      by_cases hx : (⟨a.1, ha⟩ : Λ) = q.1
      · have hax : a.1 = q.1.1 := congrArg Subtype.val hx
        refine ⟨?_, hax ▸ self_mem_near _⟩
        by_contra hc
        refine hne (sub_eq_zero.2 ?_)
        rw [hin (⟨a.1, ha⟩, a.2) q hx (hx ▸ hc)]
      · exact absurd (sub_eq_zero.2 (hoff (⟨a.1, ha⟩, a.2) q hx).symm) hne
    · simp only [hE, dite_eq_right ha, sub_zero] at hne
      have h1 : a.1 ∈ near q.1.1 := by
        by_contra h
        exact hne (h0 _ _ fun k => h (near_comm.1 k))
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a.1, h1, ha⟩, h1⟩
  have hfib : ∀ y, fib e y = ∑ x ∈ (edge Λ).filter (fun x => y ∈ near x.1),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun o o' => E (y, o) (x, o')) (fib w x) := by
    intro y
    have h1 : fib e y =
        fib (fun a => ∑ q ∈ (Finset.univ : Finset Λ) ×ˢ (Finset.univ : Finset (Fin M)), E a q * w q) y := by
      refine congrArg (WithLp.toLp 2) (funext fun o => ?_)
      rw [hea, Finset.univ_product_univ]
    rw [h1, fib_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    have h2 : (Matrix.of fun o o' => E (y, o) (x, o')) = 0 := by
      ext o o'
      by_contra h
      obtain ⟨h3, h4⟩ := hE0 (y, o) (x, o') h
      exact hx (Finset.mem_filter.2 ⟨h3, h4⟩)
    rw [h2, map_zero, zero_apply]
  have hEn : ∀ y, ∀ x ∈ edge Λ, matOpNorm (Matrix.of fun o o' => E (y, o) (x, o')) ≤ 2 * b := by
    intro y x _
    by_cases hy : y ∈ Λ
    · have h1 : (Matrix.of fun o o' => E (y, o) (x, o')) =
          (Matrix.of fun o o' => H (y, o) (x.1, o')) - block H1 ⟨y, hy⟩ x := by
        ext o o'
        simp only [hE, Matrix.of_apply, Matrix.sub_apply, dite_eq_left hy, block]
      rw [h1, two_mul]
      unfold matOpNorm
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hbH y x.1 x.2) (hbH1 _ _))
    · have h1 : (Matrix.of fun o o' => E (y, o) (x, o')) = Matrix.of fun o o' => H (y, o) (x.1, o') := by
        ext o o'
        simp only [hE, Matrix.of_apply, dite_eq_right hy, sub_zero]
      rw [h1]
      exact (hbH y x.1 x.2).trans (by linarith)
  have h1 := norm_sq_le_of_edge e w _ hEn hfib
  have h2 := sum_edge_le hΛ Rm ψ hψ hK
  have h3 : ‖e‖ ≤ 54 * b * (K * (n : ℝ) ^ 3 * ‖ψ‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow (54 * b)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  rw [hTe, norm_neg]
  exact (T.le_opNorm e).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))

end QD.PCut
