module

public import QD.Defs.M10.Coupling
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Statements.EssSelfAdjointCriterion
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Library: the deficiency spaces of a lattice matrix with logarithmically growing entries vanish

Paper proof of Proposition 15.1. For a Hermitian matrix with nearest-neighbour blocks whose entries meeting the box of
radius `R` are at most `C_H √(log(2+R))`, the operator on finitely supported vectors is densely defined, symmetric and
essentially self-adjoint. Also the facts on `latticeBM` of §15.
-/

@[expose] public section

open UnboundedSpectral
open scoped NNReal InnerProductSpace ComplexConjugate

namespace QD.Lib.LatticeSelfAdjoint

variable {Ω : Type*} {M : ℕ} (cf : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)

/-- The lattice matrix is Hermitian, for every path. -/
lemma latticeBM_herm (a b : Site × Fin M) : latticeBM cf W s ω b a = conj (latticeBM cf W s ω a b) := by
  obtain ⟨x, o⟩ := a
  obtain ⟨y, o'⟩ := b
  unfold latticeBM
  dsimp only
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rcases lt_trichotomy o o' with h | h | h
    · rw [ite_eq_right h.ne', ite_eq_right h.ne, dite_eq_right h.asymm, dite_eq_left h, dite_eq_left h]
    · subst h
      rw [ite_eq_left rfl, Complex.conj_ofReal]
    · rw [ite_eq_right h.ne, ite_eq_right h.ne', dite_eq_left h, dite_eq_right h.asymm, dite_eq_left h,
        Complex.conj_conj]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, add_comm]
    congr 1
    · split_ifs
      · rfl
      · rw [map_zero]
    · split_ifs
      · rw [Complex.conj_conj]
      · rw [map_zero]

/-- The lattice matrix vanishes away from the diagonal and the nearest-neighbour bonds. -/
lemma latticeBM_eq_zero {a b : Site × Fin M} (h : a.1 ≠ b.1) (hb : ¬ IsNNBond a.1 b.1) :
    latticeBM cf W s ω a b = 0 := by
  unfold latticeBM
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ¬ b.1 = a.1 + coordVec j := fun e => hb (by
    rw [e]
    simp [IsNNBond, coordVec, Fin.sum_univ_three, Pi.single_apply]
    fin_cases j <;> simp)
  have h2 : ¬ a.1 = b.1 + coordVec j := fun e => hb (by
    rw [e]
    simp [IsNNBond, coordVec, Fin.sum_univ_three, Pi.single_apply]
    fin_cases j <;> simp)
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The sites within `ℓ^∞` distance one of `x`. -/
def near (x : Site) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc (x i - 1) (x i + 1)

lemma mem_near {x y : Site} : y ∈ near x ↔ ∀ i, x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
  simp [near, Fintype.mem_piFinset]

lemma near_comm {x y : Site} : y ∈ near x ↔ x ∈ near y := by
  simp only [mem_near]
  exact forall_congr' fun i => by omega

lemma card_near (x : Site) : (near x).card = 27 := by
  have h : ∀ i : Fin 3, (x i + 1 + 1 - (x i - 1)).toNat = 3 := fun i => by omega
  simp only [near, Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma self_mem_near (x : Site) : x ∈ near x :=
  mem_near.2 fun i => by omega

/-- A block of the lattice matrix vanishes between sites at distance larger than one. -/
lemma latticeBM_eq_zero_of_far {a b : Site × Fin M} (h : b.1 ∉ near a.1) : latticeBM cf W s ω a b = 0 := by
  refine latticeBM_eq_zero cf W s ω (fun e => h (e ▸ self_mem_near _)) fun hb => h (mem_near.2 fun i => ?_)
  have h1 : (a.1 i - b.1 i).natAbs ≤ 1 :=
    hb ▸ Finset.single_le_sum (f := fun i => (a.1 i - b.1 i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

section Deficiency

variable {M : ℕ}


/-- The finitely supported vector with the amplitudes `f` on `F`. -/
noncomputable def vec (F : Finset (Site × Fin M)) (f : Site × Fin M → ℂ) : Hil M :=
  ∑ a ∈ F, lp.single 2 a (f a)

lemma vec_apply (F : Finset (Site × Fin M)) (f : Site × Fin M → ℂ) (a : Site × Fin M) :
    vec F f a = if a ∈ F then f a else 0 := by
  rw [vec, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  exact Finset.sum_ite_eq F a f

lemma vec_mem (F : Finset (Site × Fin M)) (f : Site × Fin M → ℂ) : vec F f ∈ finSupp M := by
  change (Function.support (vec F f : Site × Fin M → ℂ)).Finite
  refine F.finite_toSet.subset fun a ha => ?_
  by_contra h
  exact ha (by rw [vec_apply, ite_eq_right (show a ∉ F from h)])

lemma norm_sq_vec (F : Finset (Site × Fin M)) (f : Site × Fin M → ℂ) : ‖vec F f‖ ^ 2 = ∑ a ∈ F, ‖f a‖ ^ 2 := by
  have h := lp.norm_sum_single (p := 2) (E := fun _ : Site × Fin M => ℂ) (by norm_num) f F
  norm_num at h
  exact h

lemma inner_eq_sum (f g : Hil M) (F : Finset (Site × Fin M)) (h : ∀ a, a ∉ F → g a = 0) :
    ⟪f, g⟫_ℂ = ∑ a ∈ F, conj (f a) * g a := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := F) fun a ha => by rw [h a ha, inner_zero_right]]
  exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, mul_comm]

lemma dense_finSupp (M : ℕ) : Dense (finSupp M : Set (Hil M)) := by
  intro v
  have h : HasSum (fun a => lp.single 2 a (v a)) v := lp.hasSum_single (by norm_num) v
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun F => vec_mem F fun a => v a)

/-- The orbitals at the sites within distance one of the site of `a`. -/
def nbhd (a : Site × Fin M) : Finset (Site × Fin M) :=
  near a.1 ×ˢ Finset.univ

lemma mem_nbhd {a b : Site × Fin M} : b ∈ nbhd a ↔ b.1 ∈ near a.1 := by
  simp [nbhd]

lemma mem_nbhd_comm {a b : Site × Fin M} : b ∈ nbhd a ↔ a ∈ nbhd b := by
  rw [mem_nbhd, mem_nbhd, near_comm]

lemma card_nbhd (a : Site × Fin M) : (nbhd a).card = 27 * M := by
  rw [nbhd, Finset.card_product, card_near, Finset.card_univ, Fintype.card_fin]

variable {H : Mat M} (hH : ∀ a b, H b a = conj (H a b)) (h0 : ∀ a b : Site × Fin M, b.1 ∉ near a.1 → H a b = 0)

include h0 in
lemma column_apply (a b : Site × Fin M) : column H b a = H a b := by
  have hfin : (Function.support fun a => H a b).Finite := by
    refine (nbhd b).finite_toSet.subset fun c hc => ?_
    by_contra h
    exact hc (h0 c b fun k => h (mem_nbhd_comm.1 (mem_nbhd.2 k)))
  have hm : Memℓp (fun a => H a b) 2 := (memℓp_zero hfin).of_exponent_ge zero_le
  unfold column
  rw [dite_eq_left hm]

include h0 in
lemma hamOp_apply (v : (hamOp H).domain) (F : Finset (Site × Fin M)) (hv : ∀ b, b ∉ F → (v : Hil M) b = 0)
    (a : Site × Fin M) : hamOp H v a = ∑ b ∈ F, H a b * (v : Hil M) b := by
  have h : hamOp H v = ∑ b ∈ F, (v : Hil M) b • column H b := by
    change (∑ᶠ b, (v : Hil M) b • column H b) = _
    refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
    by_contra h
    exact hb (show (v : Hil M) b • column H b = 0 by rw [hv b h, zero_smul])
  rw [h, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, column_apply h0, smul_eq_mul, mul_comm]

include hH h0 in
lemma isFormalAdjoint_hamOp : (hamOp H).IsFormalAdjoint (hamOp H) := by
  intro x y
  have hx : (Function.support (((x : (hamOp H).domain) : Hil M) : Site × Fin M → ℂ)).Finite := x.2
  have hy : (Function.support (((y : (hamOp H).domain) : Hil M) : Site × Fin M → ℂ)).Finite := y.2
  have hx0 : ∀ b, b ∉ hx.toFinset → (x : Hil M) b = 0 := fun b hb => by
    by_contra h
    exact hb (hx.mem_toFinset.2 h)
  have hy0 : ∀ b, b ∉ hy.toFinset → (y : Hil M) b = 0 := fun b hb => by
    by_contra h
    exact hb (hy.mem_toFinset.2 h)
  have h1 : ⟪hamOp H x, (y : Hil M)⟫_ℂ = ∑ a ∈ hy.toFinset, conj (hamOp H x a) * (y : Hil M) a :=
    inner_eq_sum _ _ _ hy0
  have h2 : ⟪hamOp H y, (x : Hil M)⟫_ℂ = ∑ a ∈ hx.toFinset, conj (hamOp H y a) * (x : Hil M) a :=
    inner_eq_sum _ _ _ hx0
  rw [h1, ← inner_conj_symm (x : Hil M), h2, map_sum]
  simp only [hamOp_apply h0 x _ hx0, hamOp_apply h0 y _ hy0, map_sum, map_mul, Finset.sum_mul,
    Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hH b a]
  simp only [Complex.conj_conj]
  ring

include hH h0 in
/-- A vector of the adjoint domain with `H^* u = c u` solves the equation at every orbital. -/
lemma eq_at_site (u : (hamOp H).adjoint.domain) (c : ℂ) (hu : (hamOp H).adjoint u = c • (u : Hil M))
    (a : Site × Fin M) : ∑ b ∈ nbhd a, H a b * (u : Hil M) b = c * (u : Hil M) a := by
  set e : (hamOp H).domain := ⟨vec {a} fun _ => 1, vec_mem _ _⟩ with he
  have he0 : ∀ b, b ∉ ({a} : Finset (Site × Fin M)) → (e : Hil M) b = 0 := fun b hb => by
    rw [he]
    change vec {a} (fun _ => 1) b = 0
    rw [vec_apply, ite_eq_right hb]
  have he1 : (e : Hil M) a = 1 := by
    change vec {a} (fun _ => 1) a = 1
    rw [vec_apply, ite_eq_left (Finset.mem_singleton_self a)]
  have hAe : ∀ b, hamOp H e b = H b a := fun b => by
    rw [hamOp_apply h0 e {a} he0, Finset.sum_singleton, he1, mul_one]
  have hAe0 : ∀ b, b ∉ nbhd a → hamOp H e b = 0 := fun b hb => by
    rw [hAe]
    exact h0 b a fun k => hb (mem_nbhd_comm.1 (mem_nbhd.2 k))
  have h := LinearPMap.adjoint_isFormalAdjoint (T := hamOp H) (dense_finSupp M) u e
  have h1 : ⟪(hamOp H).adjoint u, (e : Hil M)⟫_ℂ = conj (c * (u : Hil M) a) := by
    rw [inner_eq_sum _ _ {a} he0, Finset.sum_singleton, he1, mul_one, hu]
    rfl
  have h2 : ⟪(u : Hil M), hamOp H e⟫_ℂ = conj (∑ b ∈ nbhd a, H a b * (u : Hil M) b) := by
    rw [inner_eq_sum _ _ _ hAe0, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hAe, map_mul, mul_comm, hH a b]
  rw [h1, h2] at h
  exact ((starRingEnd ℂ).injective h).symm

/-- The sites of the box of radius `N` about the origin, with their orbitals. -/
def ball (M N : ℕ) : Finset (Site × Fin M) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) ×ˢ Finset.univ

lemma mem_ball {N : ℕ} {a : Site × Fin M} : a ∈ ball M N ↔ supDist a.1 0 ≤ N := by
  rw [supDist, Finset.sup_le_iff]
  simp only [ball, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true, true_implies,
    Pi.zero_apply, sub_zero]
  exact forall_congr' fun i => by omega

/-- The cutoff `Φ_R(x) = min{1, (2 - |x|_∞/R)_+}`. -/
noncomputable def phi (n : ℕ) (x : Site) : ℝ :=
  min 1 (max 0 (2 - (supDist x 0 : ℝ) / n))

lemma abs_phi_sub_le {n : ℕ} (hn : 1 ≤ n) {x y : Site} (h : y ∈ near x) : |phi n y - phi n x| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ x y : Site, y ∈ near x → supDist y 0 ≤ supDist x 0 + 1 := fun x y h => by
    refine Finset.sup_le fun i hi => ?_
    have h1 := Finset.le_sup (f := fun i => (x i - (0 : Site) i).natAbs) hi
    have h2 := mem_near.1 h i
    simp only [Pi.zero_apply, sub_zero] at h1 ⊢
    change _ ≤ (Finset.univ.sup fun i => (x i - (0 : Site) i).natAbs) + 1
    simp only [Pi.zero_apply, sub_zero]
    omega
  have h1 : (supDist y 0 : ℝ) ≤ supDist x 0 + 1 := by exact_mod_cast key x y h
  have h2 : (supDist x 0 : ℝ) ≤ supDist y 0 + 1 := by exact_mod_cast key y x (near_comm.1 h)
  set U : ℝ := 2 - (supDist y 0 : ℝ) / n with hU
  set V : ℝ := 2 - (supDist x 0 : ℝ) / n with hV
  have h3 : |U - V| ≤ 1 / (n : ℝ) := by
    have e : U - V = ((supDist x 0 : ℝ) - supDist y 0) / n := by
      rw [hU, hV]
      ring
    rw [e, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn'.le
  have h4 : |max (0 : ℝ) U - max 0 V| ≤ |U - V| := by
    have := abs_max_sub_max_le_abs U V (0 : ℝ)
    rwa [max_comm U, max_comm V] at this
  have h5 : |min (1 : ℝ) (max 0 U) - min 1 (max 0 V)| ≤ |max (0 : ℝ) U - max 0 V| := by
    have := abs_min_sub_min_le_max (1 : ℝ) (max 0 U) 1 (max 0 V)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (max (0 : ℝ) U - max 0 V))] at this
  change |min (1 : ℝ) (max 0 U) - min 1 (max 0 V)| ≤ 1 / (n : ℝ)
  exact h5.trans (h4.trans h3)

lemma phi_eq_zero {n : ℕ} (hn : 1 ≤ n) {a : Site × Fin M} (h : a ∉ ball M (2 * n)) : phi n a.1 = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mem_ball, not_le] at h
  have h1 : (2 : ℝ) ≤ (supDist a.1 0 : ℝ) / n := by
    rw [le_div_iff₀ hn']
    exact_mod_cast h.le
  unfold phi
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma phi_eq_one {n : ℕ} (hn : 1 ≤ n) {x : Site} (h : supDist x 0 ≤ n) : phi n x = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (supDist x 0 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast h
  unfold phi
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Schur's test for the neighbourhood kernel. -/
lemma sum_mul_sum_nbhd_le (F : Finset (Site × Fin M)) (v u : Hil M) :
    ∑ a ∈ F, ‖v a‖ * ∑ b ∈ nbhd a, ‖u b‖ ≤ 27 * M * √(∑ a ∈ F, ‖v a‖ ^ 2) * ‖u‖ := by
  set G := F.biUnion nbhd with hG
  have h1 : ∑ a ∈ F, (∑ b ∈ nbhd a, ‖u b‖) ^ 2 ≤ (27 * M) ^ 2 * ‖u‖ ^ 2 := by
    have h2 : ∀ a ∈ F, (∑ b ∈ nbhd a, ‖u b‖) ^ 2 ≤ (27 * M) * ∑ b ∈ nbhd a, ‖u b‖ ^ 2 := by
      intro a _
      have := sq_sum_le_card_mul_sum_sq (s := nbhd a) (f := fun b => ‖u b‖)
      rw [card_nbhd] at this
      exact_mod_cast this
    have h3 : ∑ a ∈ F, ∑ b ∈ nbhd a, ‖u b‖ ^ 2 ≤ (27 * M) * ∑ b ∈ G, ‖u b‖ ^ 2 := by
      rw [Finset.sum_comm' (t' := G) (s' := fun b => F.filter fun a => b ∈ nbhd a), Finset.mul_sum]
      · refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : (F.filter fun a => b ∈ nbhd a).card ≤ 27 * M := by
          rw [← card_nbhd b]
          exact Finset.card_le_card fun a ha => mem_nbhd_comm.1 (Finset.mem_filter.1 ha).2
        exact_mod_cast this
      · intro a b
        simp only [Finset.mem_filter, hG, Finset.mem_biUnion]
        exact ⟨fun h => ⟨⟨h.1, h.2⟩, a, h.1, h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
    have h4 : ∑ b ∈ G, ‖u b‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) u G
      norm_num at this
      exact this
    calc ∑ a ∈ F, (∑ b ∈ nbhd a, ‖u b‖) ^ 2 ≤ ∑ a ∈ F, (27 * M) * ∑ b ∈ nbhd a, ‖u b‖ ^ 2 :=
          Finset.sum_le_sum h2
      _ = (27 * M) * ∑ a ∈ F, ∑ b ∈ nbhd a, ‖u b‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (27 * M) * ((27 * M) * ‖u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (27 * M) ^ 2 * ‖u‖ ^ 2 := by ring
  refine (Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans ?_
  have h5 : √(∑ a ∈ F, (∑ b ∈ nbhd a, ‖u b‖) ^ 2) ≤ 27 * M * ‖u‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans_eq (by ring)⟩
  refine (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)).trans_eq ?_
  ring

include hH h0 in
/-- The commutator bound: for a solution `u`, the cutoff `Φ_n u` is small. -/
lemma norm_cutoff_le (u : Hil M) (c : ℂ) (hc1 : |c.im| = 1)
    (hu : ∀ a, ∑ b ∈ nbhd a, H a b * u b = c * u a) (n : ℕ) (hn : 1 ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (hb : ∀ a b : Site × Fin M, supDist a.1 0 ≤ 2 * n → ‖H a b‖ ≤ κ) :
    ‖vec (ball M (2 * n)) fun a => (phi n a.1 : ℂ) * u a‖ ≤ κ / n * (27 * M) * ‖u‖ := by
  set F := ball M (2 * n) with hF
  set v : (hamOp H).domain := ⟨vec F fun a => (phi n a.1 : ℂ) * u a, vec_mem _ _⟩ with hv
  have hvF : ∀ a, a ∉ F → (v : Hil M) a = 0 := fun a ha => by
    change vec F (fun a => (phi n a.1 : ℂ) * u a) a = 0
    rw [vec_apply, ite_eq_right ha]
  have hva : ∀ a, (v : Hil M) a = (phi n a.1 : ℂ) * u a := fun a => by
    change vec F (fun a => (phi n a.1 : ℂ) * u a) a = _
    rw [vec_apply]
    split_ifs with h
    · rfl
    · rw [phi_eq_zero hn h, Complex.ofReal_zero, zero_mul]
  set K : Site × Fin M → ℂ := fun a => ∑ b ∈ nbhd a, H a b * ((phi n b.1 - phi n a.1 : ℝ) : ℂ) * u b with hK
  have hAv : ∀ a, hamOp H v a = c * (v : Hil M) a + K a := by
    intro a
    have h1 : hamOp H v a = ∑ b ∈ nbhd a, H a b * (v : Hil M) b := by
      rw [hamOp_apply h0 v F hvF]
      have e1 : ∑ b ∈ F, H a b * (v : Hil M) b = ∑ b ∈ F ∩ nbhd a, H a b * (v : Hil M) b := by
        refine (Finset.sum_subset Finset.inter_subset_left fun b hbF hbn => ?_).symm
        rw [h0 a b fun k => hbn (Finset.mem_inter.2 ⟨hbF, mem_nbhd.2 k⟩), zero_mul]
      have e2 : ∑ b ∈ nbhd a, H a b * (v : Hil M) b = ∑ b ∈ F ∩ nbhd a, H a b * (v : Hil M) b := by
        refine (Finset.sum_subset Finset.inter_subset_right fun b hbn hbF => ?_).symm
        rw [hvF b fun k => hbF (Finset.mem_inter.2 ⟨k, hbn⟩), mul_zero]
      rw [e1, e2]
    have h2 : c * (v : Hil M) a = ∑ b ∈ nbhd a, H a b * (phi n a.1 : ℂ) * u b := by
      rw [hva, mul_left_comm, ← hu a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2]
    simp only [hK]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hva]
    push_cast
    ring
  have hreal : (⟪(v : Hil M), hamOp H v⟫_ℂ).im = 0 := by
    have h1 := isFormalAdjoint_hamOp hH h0 v v
    have h2 := inner_conj_symm (𝕜 := ℂ) (v : Hil M) (hamOp H v)
    rw [h1] at h2
    exact Complex.conj_eq_iff_im.1 h2
  have hsplit : ⟪(v : Hil M), hamOp H v⟫_ℂ =
      c * ((‖(v : Hil M)‖ ^ 2 : ℝ) : ℂ) + ∑ a ∈ F, conj ((v : Hil M) a) * K a := by
    have h1 : ⟪hamOp H v, (v : Hil M)⟫_ℂ = ∑ a ∈ F, conj (hamOp H v a) * (v : Hil M) a :=
      inner_eq_sum _ _ _ hvF
    have h3 : ((‖(v : Hil M)‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ F, conj ((v : Hil M) a) * (v : Hil M) a := by
      have h4 : ⟪(v : Hil M), (v : Hil M)⟫_ℂ = ∑ a ∈ F, conj ((v : Hil M) a) * (v : Hil M) a :=
        inner_eq_sum _ _ _ hvF
      rw [← h4, inner_self_eq_norm_sq_to_K]
      norm_num
    rw [← inner_conj_symm, h1, map_sum, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_conj, hAv]
    ring
  have hle : ‖(v : Hil M)‖ ^ 2 ≤ ∑ a ∈ F, ‖(v : Hil M) a‖ * ‖K a‖ := by
    have h1 : c.im * ‖(v : Hil M)‖ ^ 2 = -(∑ a ∈ F, conj ((v : Hil M) a) * K a).im := by
      rw [hsplit, Complex.add_im, Complex.im_mul_ofReal] at hreal
      linarith
    have h2 := congrArg abs h1
    rw [abs_mul, hc1, one_mul, abs_of_nonneg (sq_nonneg _), abs_neg] at h2
    rw [h2]
    refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, RCLike.norm_conj]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hKle : ∀ a ∈ F, ‖K a‖ ≤ κ / n * ∑ b ∈ nbhd a, ‖u b‖ := by
    intro a ha
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hbn => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb a b (mem_ball.1 ha)) (abs_phi_sub_le hn (mem_nbhd.1 hbn))
      (abs_nonneg _) hκ) (norm_nonneg _)
  have hsq : √(∑ a ∈ F, ‖(v : Hil M) a‖ ^ 2) = ‖(v : Hil M)‖ := by
    have h1 : ‖(v : Hil M)‖ ^ 2 = ∑ a ∈ F, ‖(v : Hil M) a‖ ^ 2 := by
      change ‖vec F fun a => (phi n a.1 : ℂ) * u a‖ ^ 2 = _
      rw [norm_sq_vec]
      exact Finset.sum_congr rfl fun a ha => by rw [hva]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hfin : ‖(v : Hil M)‖ ^ 2 ≤ ‖(v : Hil M)‖ * (κ / n * (27 * M) * ‖u‖) := by
    refine hle.trans ?_
    refine (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hKle a ha) (norm_nonneg _)).trans ?_
    simp_rw [mul_left_comm _ (κ / (n : ℝ))]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sum_nbhd_le F (v : Hil M) u)
      (div_nonneg hκ hn'.le)).trans_eq ?_
    rw [hsq]
    ring
  change ‖(v : Hil M)‖ ≤ _
  rcases (norm_nonneg (v : Hil M)).eq_or_lt with h | h
  · rw [← h]
    positivity
  rw [sq] at hfin
  exact le_of_mul_le_mul_left hfin h

include hH h0 in
/-- A square-summable solution of `H u = ± i u` vanishes. -/
lemma solution_eq_zero (CH : ℝ)
    (hgr : ∀ R : ℝ, 1 ≤ R → ∀ a b : Site × Fin M, (supDist a.1 0 : ℝ) ≤ R → ‖H a b‖ ≤ CH * √(Real.log (2 + R)))
    (u : Hil M) (c : ℂ) (hc1 : |c.im| = 1) (hu : ∀ a, ∑ b ∈ nbhd a, H a b * u b = c * u a) :
    u = 0 := by
  refine lp.ext (funext fun a₀ => ?_)
  change u a₀ = 0
  rw [← norm_le_zero_iff]
  set D := max CH 0 * √3 * (27 * M) * ‖u‖ with hD
  have hlim : Filter.Tendsto (fun n : ℕ => D * (√(n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul D
    rwa [mul_zero] at this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (supDist a₀.1 0))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set κ := max CH 0 * √(Real.log (2 + 2 * n)) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hb : ∀ a b : Site × Fin M, supDist a.1 0 ≤ 2 * n → ‖H a b‖ ≤ κ := fun a b h => by
    refine (hgr (2 * n) (by linarith) a b (by exact_mod_cast h)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have h1 := norm_cutoff_le hH h0 u c hc1 hu n hn1 κ hκ0 hb
  have h2 : ‖u a₀‖ ≤ ‖vec (ball M (2 * n)) fun a => (phi n a.1 : ℂ) * u a‖ := by
    have h3 := lp.norm_apply_le_norm (p := 2) (by norm_num) (vec (ball M (2 * n)) fun a => (phi n a.1 : ℂ) * u a) a₀
    have h4 : a₀ ∈ ball M (2 * n) := mem_ball.2 (le_trans (le_max_right _ _) (hn.trans (by omega)))
    rwa [vec_apply, ite_eq_left h4, phi_eq_one hn1 (le_trans (le_max_right _ _) hn), Complex.ofReal_one,
      one_mul] at h3
  refine h2.trans (h1.trans ?_)
  have h5 : √(Real.log (2 + 2 * n)) ≤ √3 * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    refine Real.sqrt_le_sqrt ?_
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + 2 * n by positivity)
    linarith
  have h6 : κ / n ≤ max CH 0 * √3 * (√(n : ℝ))⁻¹ := by
    have h7 : √(n : ℝ) / n = (√(n : ℝ))⁻¹ := Real.sqrt_div_self
    rw [← h7, div_eq_mul_inv, div_eq_mul_inv]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (le_max_right _ _)) (inv_nonneg.2 hn'.le)) (le_of_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [hD]
  ring

include hH h0 in
/-- **Essential self-adjointness** of `H` on the finitely supported vectors. -/
lemma isEssentiallySelfAdjoint_hamOp (hcrit : UnboundedSpectral.EssSelfAdjointCriterion.Stmt) (CH : ℝ)
    (hgr : ∀ R : ℝ, 1 ≤ R → ∀ a b : Site × Fin M, (supDist a.1 0 : ℝ) ≤ R → ‖H a b‖ ≤ CH * √(Real.log (2 + R))) :
    IsEssentiallySelfAdjoint (hamOp H) := by
  refine (hcrit (Hil M) (hamOp H) (dense_finSupp M) (isFormalAdjoint_hamOp hH h0)).2.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact solution_eq_zero hH h0 CH hgr u Complex.I (by simp) (eq_at_site hH h0 u _ hu)
  · refine solution_eq_zero hH h0 CH hgr u (-Complex.I) (by simp) (eq_at_site hH h0 u _ ?_)
    rw [hu, neg_smul]

end Deficiency

end QD.Lib.LatticeSelfAdjoint
