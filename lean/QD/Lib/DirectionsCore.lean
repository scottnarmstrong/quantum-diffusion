module

public import QD.Statements.M5.M5Directions
public import QD.Statements.Background.CauchyInterlacing
public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Lib.DiagonalBound
public import QD.Lib.DiagonalCount
public import QD.Lib.ImaginaryTools
public import QD.Lib.PersistShared
public import QD.Lib.SmoothBoxes
public import QD.Lib.LengthLarge
public import QD.Lib.CubeLaw
public import QD.Lib.PropagationShared
public import QD.Lib.BoundaryLevels

/-!
# Library: the bounds in every orbital direction, given the count at every site (proof of Lemma 14.9)

The helpers of the proof of Lemma 14.9, moved from `QD.Proofs.M9Directions` for the Lemma 14.9 statement: the local regions of
the candidates, the passage of the count to a region by interlacing, the sum of
the exceptional events, and the scalar estimates. `exists_prob_le` collects them: from Proposition 9.2 there is a constant
`C` such that, if `c_rad ≤ γ/(10^7 (C+1)(N_*+1))`, `M` is large and the count of `M9CountstepClaim` with `k_* = 3` fails at
each
site with probability at most `J^{-D₁}`, the bounds (14.10) hold outside probability
`8J^{240-D₁} + 72J^{480-γM/8000}`. It is conditional on the count and states none of the statements.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexOrder

namespace QD.Lib.DirectionsCore

open QD.Lib.Smooth

/-! ### The local regions of the candidates (proof of Lemma 14.9) -/

/-- The vertex number `k` of the path from `p` to `q`: every coordinate moves by at most `k` towards that of `q`. -/
def step (p q : Fin 3 → ℤ) (k : ℕ) : Fin 3 → ℤ :=
  fun i => p i + max (-(k : ℤ)) (min (q i - p i) k)

/-- The lower corner of the cube of side five centred at `v`, shifted inwards at the faces of `cube b n`. -/
def corner (b : Fin 3 → ℤ) (n : ℕ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => max (b i) (min (v i - 3) (b i + n - 5))

/-- The indices of the candidates: `N` offsets in the box of radius `r`. -/
abbrev Cand (N r : ℕ) : Type :=
  Fin N → Fin 3 → Fin (2 * r + 1)

/-- The `i`-th site of the candidate `t` of `x`. -/
def site {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (i : Fin N) : Fin 3 → ℤ :=
  fun k => x k + (t i k).1 - r

/-- The `i`-th point of the chain `x, site 0, site 1, …`. -/
def node {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (i : ℕ) : Fin 3 → ℤ :=
  if h : 0 < i ∧ i - 1 < N then site x t ⟨i - 1, h.2⟩ else x

/-- The vertex number `m` of the chain of paths; each path has `2r + 1` vertices. -/
def vtx {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (m : ℕ) : Fin 3 → ℤ :=
  step (node x t (m / (2 * r + 1))) (node x t (m / (2 * r + 1) + 1)) (m % (2 * r + 1))

/-- The region of the candidate `t` of `x` in `cube b n`. -/
def region (b : Fin 3 → ℤ) (n : ℕ) {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) : Finset (Fin 3 → ℤ) :=
  (Finset.range (N * (2 * r + 1))).biUnion fun m => cube (corner b n (vtx x t m)) 5

lemma step_zero (p q : Fin 3 → ℤ) : step p q 0 = p := by
  funext i
  simp only [step]
  omega

lemma step_of_le {p q : Fin 3 → ℤ} {k : ℕ} (h : ∀ i, (p i - q i).natAbs ≤ k) : step p q k = q := by
  funext i
  have := h i
  simp only [step]
  omega

lemma step_close (p q : Fin 3 → ℤ) (k : ℕ) (i : Fin 3) : (step p q k i - step p q (k + 1) i).natAbs ≤ 1 := by
  simp only [step]
  omega

lemma step_mem {p q b : Fin 3 → ℤ} {n k : ℕ} (hp : p ∈ cube b n) (hq : q ∈ cube b n) : step p q k ∈ cube b n := by
  rw [mem_cube_iff] at hp hq ⊢
  intro i
  have h1 := hp i
  have h2 := hq i
  simp only [step]
  omega

lemma cube_corner_subset {b v : Fin 3 → ℤ} {n : ℕ} (hn : 5 ≤ n) : cube (corner b n v) 5 ⊆ cube b n := by
  intro y hy
  rw [mem_cube_iff] at hy ⊢
  intro i
  have := hy i
  simp only [corner] at this
  omega

lemma mem_cube_corner {b v y : Fin 3 → ℤ} {n : ℕ} (hn : 5 ≤ n) (hv : v ∈ cube b n) (hy : y ∈ cube b n)
    (h : ∀ i, (v i - y i).natAbs ≤ 2) : y ∈ cube (corner b n v) 5 := by
  rw [mem_cube_iff] at hv hy ⊢
  intro i
  have h1 := hv i
  have h2 := hy i
  have h3 := h i
  simp only [corner]
  omega

/-- The cubes of two neighbouring vertices share a cube of side three. -/
lemma cube_overlap (b : Fin 3 → ℤ) (n : ℕ) {v w : Fin 3 → ℤ} (h : ∀ i, (v i - w i).natAbs ≤ 1) :
    ∃ d, cube d 3 ⊆ cube (corner b n v) 5 ∩ cube (corner b n w) 5 := by
  refine ⟨fun i => max (corner b n v i) (corner b n w i), fun y hy => ?_⟩
  rw [Finset.mem_inter, mem_cube_iff, mem_cube_iff]
  rw [mem_cube_iff] at hy
  have key : ∀ i, (corner b n v i - corner b n w i).natAbs ≤ 1 := fun i => by
    have := h i
    simp only [corner]
    omega
  constructor <;> intro i <;> have h1 := hy i <;> have h2 := key i <;> omega

/-- A chain of vertices with neighbouring consecutive vertices gives a local region for its first vertex. -/
lemma isLocalRegion_chain {b x : Fin 3 → ℤ} {n m : ℕ} (hn : 5 ≤ n) (v : ℕ → Fin 3 → ℤ) (h0 : v 0 = x)
    (hv : ∀ k ≤ m, v k ∈ cube b n) (hstep : ∀ k < m, ∀ i, (v k i - v (k + 1) i).natAbs ≤ 1) :
    M5.IsLocalRegion (cube b n) x ((Finset.range (m + 1)).biUnion fun k => cube (corner b n (v k)) 5) := by
  have hx : x ∈ cube b n := h0 ▸ hv 0 (Nat.zero_le _)
  have hU : (Finset.range (m + 1)).biUnion (fun k => cube (corner b n (v k)) 5) =
      Finset.univ.biUnion fun k : Fin (m + 1) => cube (corner b n (v k)) 5 := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ => ⟨k.1, k.2, h⟩⟩
  refine ⟨hx, ?_, fun y hy h => ?_, m, fun k => corner b n (v k), fun _ => 5,
    fun k => ⟨by norm_num, cube_corner_subset hn⟩, hU, fun k => cube_overlap b n (hstep k.1 k.2)⟩
  · exact Finset.biUnion_subset.2 fun k _ => cube_corner_subset hn
  · refine Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), ?_⟩
    rw [h0]
    refine mem_cube_corner hn hx hy fun i => ?_
    have h1 : |(x - y) i| ≤ Site.norm1 (x - y) :=
      Finset.single_le_sum (f := fun i => |(x - y) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := h1.trans h
    rw [Pi.sub_apply, abs_le] at h2
    omega

lemma node_zero {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) : node x t 0 = x :=
  dite_eq_right fun h => Nat.lt_irrefl 0 h.1

lemma node_succ {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (i : Fin N) : node x t (i.1 + 1) = site x t i := by
  have h : 0 < i.1 + 1 ∧ i.1 + 1 - 1 < N := ⟨Nat.succ_pos _, i.2⟩
  rw [node, dite_eq_left h]
  congr 1

lemma node_dist {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (m : ℕ) (k : Fin 3) :
    (node x t m k - node x t (m + 1) k).natAbs ≤ 2 * r := by
  have h : ∀ m, (x k - node x t m k).natAbs ≤ r ∧ (m = 0 → node x t m k = x k) := by
    intro m
    unfold node
    split_ifs with h
    · have := (t ⟨m - 1, h.2⟩ k).2
      refine ⟨?_, fun h0 => absurd h.1 (by omega)⟩
      simp only [site]
      omega
    · exact ⟨by simp, fun _ => rfl⟩
  have h1 := (h m).1
  have h2 := (h (m + 1)).1
  omega

lemma node_mem {N r : ℕ} {Λ : Finset (Fin 3 → ℤ)} {x : Fin 3 → ℤ} {t : Cand N r} (hx : x ∈ Λ)
    (ht : ∀ i, site x t i ∈ Λ) (m : ℕ) : node x t m ∈ Λ := by
  unfold node
  split_ifs
  exacts [ht _, hx]

lemma vtx_close {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) (m : ℕ) (i : Fin 3) :
    (vtx x t m i - vtx x t (m + 1) i).natAbs ≤ 1 := by
  have hpos : 0 < 2 * r + 1 := Nat.succ_pos _
  have hdm := Nat.div_add_mod m (2 * r + 1)
  have hmod := Nat.mod_lt m hpos
  set q := m / (2 * r + 1) with hq
  set k := m % (2 * r + 1) with hk
  rcases Nat.lt_or_ge k (2 * r) with h | h
  · have e : m + 1 = (k + 1) + (2 * r + 1) * q := by omega
    have e1 : (m + 1) / (2 * r + 1) = q := by
      rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
    have e2 : (m + 1) % (2 * r + 1) = k + 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    unfold vtx
    rw [e1, e2]
    exact step_close _ _ _ _
  · have e : m + 1 = (2 * r + 1) * (q + 1) := by
      rw [Nat.mul_succ]
      omega
    have e1 : (m + 1) / (2 * r + 1) = q + 1 := by rw [e, Nat.mul_div_cancel_left _ hpos]
    have e2 : (m + 1) % (2 * r + 1) = 0 := by rw [e, Nat.mul_mod_right]
    have e3 : step (node x t q) (node x t (q + 1)) k = node x t (q + 1) :=
      step_of_le fun j => (node_dist x t q j).trans h
    unfold vtx
    rw [e1, e2, ← hq, ← hk, e3, step_zero, sub_self]
    exact Nat.zero_le _

/-- The region of a candidate whose sites lie in the cube is a local region for `x`. -/
lemma isLocalRegion_region {b x : Fin 3 → ℤ} {n N r : ℕ} (hn : 5 ≤ n) (hN : 0 < N) {t : Cand N r}
    (hx : x ∈ cube b n) (ht : ∀ i, site x t i ∈ cube b n) : M5.IsLocalRegion (cube b n) x (region b n x t) := by
  have hm : N * (2 * r + 1) - 1 + 1 = N * (2 * r + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos _))
  unfold region
  rw [← hm]
  refine isLocalRegion_chain hn (vtx x t) ?_ (fun k _ => ?_) fun k _ i => vtx_close x t k i
  · rw [vtx, Nat.zero_div, Nat.zero_mod, step_zero, node_zero]
  · exact step_mem (node_mem hx ht _) (node_mem hx ht _)

lemma card_region_le (b : Fin 3 → ℤ) (n : ℕ) {N r : ℕ} (x : Fin 3 → ℤ) (t : Cand N r) :
    (region b n x t).card ≤ 250 * N * (1 + r) := by
  have h5 : ∀ c : Fin 3 → ℤ, (cube c 5).card = 125 := fun c => QD.Lib.PersistShared.card_cube ⟨c, rfl⟩
  refine Finset.card_biUnion_le.trans ?_
  simp only [h5, Finset.sum_const, Finset.card_range, smul_eq_mul]
  nlinarith

/-- A vertex of the chain lies in the region. -/
lemma site_mem_region {b x : Fin 3 → ℤ} {n N r : ℕ} (hn : 5 ≤ n) {t : Cand N r} (ht : ∀ i, site x t i ∈ cube b n)
    (i : Fin N) : site x t i ∈ region b n x t := by
  have hpos : 0 < 2 * r + 1 := Nat.succ_pos _
  set m := 2 * r + (2 * r + 1) * i.1 with hm
  have e1 : m / (2 * r + 1) = i.1 := by
    rw [hm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  have e2 : m % (2 * r + 1) = 2 * r := by
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hv : vtx x t m = site x t i := by
    unfold vtx
    rw [e1, e2, ← node_succ]
    exact step_of_le fun j => node_dist x t i.1 j
  refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt i.2)
    rw [Nat.succ_mul, mul_comm i.1] at h1
    omega
  · rw [hv]
    exact mem_cube_corner hn (ht i) (ht i) fun j => by simp

/-- Every nonempty set of at most `N` sites within distance `r` of `x` is listed by a candidate, whose region contains it. -/
lemma exists_cand {b : Fin 3 → ℤ} {n N r : ℕ} (hn : 5 ≤ n) (x : Fin 3 → ℤ) (A : Finset (cube b n))
    (hA : A.Nonempty) (hcard : A.card ≤ N) (hr : ∀ z ∈ A, supDist x z.1 ≤ r) :
    ∃ t : Cand N r, (∀ i, site x t i ∈ cube b n) ∧ ∀ z ∈ A, z.1 ∈ region b n x t := by
  have hc : 0 < A.card := Finset.card_pos.2 hA
  set f : Fin N → A := fun i =>
    if h : i.1 < A.card then A.equivFin.symm ⟨i.1, h⟩ else A.equivFin.symm ⟨0, hc⟩ with hf
  have hsurj : ∀ z ∈ A, ∃ i, ((f i : cube b n)) = z := by
    intro z hz
    have h2 := (A.equivFin ⟨z, hz⟩).2
    refine ⟨⟨(A.equivFin ⟨z, hz⟩).1, lt_of_lt_of_le h2 hcard⟩, ?_⟩
    simp only [hf, dite_eq_left h2, Fin.eta, Equiv.symm_apply_apply]
  have hd : ∀ (z : A) (k : Fin 3), (x k - (z : cube b n).1 k).natAbs ≤ r := fun z k =>
    (Finset.le_sup (f := fun k => (x k - (z : cube b n).1 k).natAbs) (Finset.mem_univ k)).trans (hr _ z.2)
  set t : Cand N r := fun i k => ⟨((f i : cube b n).1 k - x k + r).toNat, by
    have := hd (f i) k
    omega⟩ with ht
  have hs : ∀ i, site x t i = (f i : cube b n).1 := by
    intro i
    funext k
    have := hd (f i) k
    simp only [site, ht]
    omega
  have hmem : ∀ i, site x t i ∈ cube b n := fun i => hs i ▸ (f i : cube b n).2
  refine ⟨t, hmem, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hsurj z hz
  rw [← hi, ← hs i]
  exact site_mem_region hn hmem i

/-! ### The linear algebra (proof of Lemma 14.9) -/

/-- The compression to `I ⊆ K` is a compression of the compression to `K` by orthonormal coordinate vectors. -/
lemma compress_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ) {I K : Finset ι} (h : I ⊆ K) :
    ∃ U : Matrix K I ℂ, Uᴴ * U = 1 ∧ Uᴴ * compress Z K * U = compress Z I := by
  set U : Matrix K I ℂ := (1 : Matrix K K ℂ).submatrix id fun i => ⟨i.1, h i.2⟩ with hU
  have hinj : Function.Injective fun i : I => (⟨i.1, h i.2⟩ : K) := fun i j e =>
    Subtype.ext (Subtype.mk.inj e)
  have hUc : Uᴴ = (1 : Matrix K K ℂ).submatrix (fun i : I => (⟨i.1, h i.2⟩ : K)) id := by
    rw [hU, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  refine ⟨U, ?_, ?_⟩
  · rw [hUc, hU, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ hinj]
  · have e1 : ∀ (i : I) (k : K), (Uᴴ * compress Z K) i k = compress Z K ⟨i.1, h i.2⟩ k := fun i k => by
      rw [hUc, Matrix.mul_apply]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    ext i j
    rw [Matrix.mul_apply]
    simp only [e1]
    simp only [hU, Matrix.submatrix_apply, id_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl

/-- The count on the sites of `A` gives the eigenvalue bound on the sites of any region `Ω ⊇ A` (proof of Lemma
14.9). -/
lemma le_eigDesc_region (hI : QD.CauchyInterlacing.Stmt) {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (hM : 1 ≤ M)
    {Y : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hY : ∀ K : Finset (σ × Fin M), (compress (matImPart Y) K).IsHermitian)
    {A Ω : Finset σ} (hAΩ : A ⊆ Ω) {t : ℝ}
    (hc : 3 * M ≤ eigCountAtLeast (compress (matImPart Y) (orbitalsOf M A)) t) :
    t ≤ eigDesc (compress (matImPart Y) (orbitalsOf M Ω)) (3 * M) := by
  have hsub : orbitalsOf M A ⊆ orbitalsOf M Ω := Finset.product_subset_product_left hAΩ
  obtain ⟨hcard, ht⟩ := QD.Lib.DiagonalCount.le_eigDesc_of_count (hY _) (by omega) hc
  obtain ⟨U, hU, hUc⟩ := compress_of_subset (matImPart Y) hsub
  have h := (hI (orbitalsOf M Ω) (orbitalsOf M A) _ (hY _)).1 U hU (3 * M) (by omega) hcard
  rw [hUc] at h
  exact ht.trans h.2

/-! ### The exceptional events (proof of Lemma 14.9) -/

section Events

variable {o : Fin 3 → ℤ} {n M N r : ℕ}

/-- The region of the candidate `t` of `x`, as a set of sites of the cube. -/
abbrev reg (x : cube o n) (t : Cand N r) : Finset (cube o n) :=
  (region o n x.1 t).subtype (· ∈ cube o n)

/-- The count of Proposition 14.1 with `k_* = 3` fails at `x`. -/
def NoCount (N r M : ℕ) (lam : ℝ) (x : cube o n) (Y : Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ) : Prop :=
  ¬ ∃ A : Finset (cube o n), A.Nonempty ∧ A.card ≤ N ∧ (∀ y ∈ A, supDist x.1 y.1 ≤ r) ∧
    3 * M ≤ eigCountAtLeast (compress (matImPart Y) (orbitalsOf M A)) lam

/-- The event of (9.5) for the region of the candidate `t` of `x`. -/
def SiteBad (b₀ u : ℝ) (x : cube o n) (t : Cand N r) (Y : Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ) : Prop :=
  (∀ i, site x.1 t i ∈ cube o n) ∧ M5.HasCount (reg x t) b₀ Y ∧
    Real.exp (500 * u) < max (matOpNorm (block Y x x)) (matOpNorm (block (matImPart Y) x x)⁻¹)

/-- The event of (9.6) for the regions of the candidates `t` of `x` and `t'` of `y`. -/
def PairBad (b₀ u : ℝ) (x y : cube o n) (t t' : Cand N r) (Y : Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ) :
    Prop :=
  x ≠ y ∧ (∀ i, site x.1 t i ∈ cube o n) ∧ (∀ i, site y.1 t' i ∈ cube o n) ∧ M5.HasCount (reg x t) b₀ Y ∧
    M5.HasCount (reg y t') b₀ Y ∧ Real.exp (500 * u) < matOpNorm (block Y x y)

/-- Outside the exceptional events, the bounds (14.10) hold at every site (proof of Lemma 14.9). -/
lemma bounds_of_good (hI : QD.CauchyInterlacing.Stmt) (hn : 5 ≤ n) (hM : 1 ≤ M)
    {H : Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {b₀ u J γ lam : ℝ} (hJ : 0 < J) (hu : Real.exp (500 * u) = J ^ γ) (hb : Real.exp (-b₀) = lam)
    (hcount : ∀ x : cube o n, ¬ NoCount N r M lam x (matResolvent H z))
    (hinv : ∀ x : cube o n, IsUnit (block (matImPart (matResolvent H z)) x x))
    (hsite : ∀ (x : cube o n) (t : Cand N r), ¬ SiteBad b₀ u x t (matResolvent H z))
    (hpair : ∀ (x y : cube o n) (t t' : Cand N r), ¬ PairBad b₀ u x y t t' (matResolvent H z)) (x : cube o n) :
    (∀ y : cube o n, matOpNorm (block (matResolvent H z) x y) ≤ J ^ γ) ∧
      (block (matImPart (matResolvent H z)) x x - ((J ^ (-γ) : ℝ) : ℂ) • 1).PosSemidef := by
  set Y := matResolvent H z with hY
  have hIm : (matImPart Y).PosSemidef := by
    have h : matImPart Y = (z.im : ℂ) • (Yᴴ * Y) := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
    rw [h]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hz.le)
  -- a candidate with its count, for every site
  have hgood : ∀ x : cube o n, ∃ t : Cand N r, (∀ i, site x.1 t i ∈ cube o n) ∧ M5.HasCount (reg x t) b₀ Y := by
    intro x
    obtain ⟨A, hA, hAc, hAr, hcnt⟩ := not_not.1 (hcount x)
    obtain ⟨t, ht, hAt⟩ := exists_cand hn x.1 A hA hAc hAr
    refine ⟨t, ht, ?_⟩
    have hsub : A ⊆ reg x t := fun y hy => Finset.mem_subtype.2 (hAt y hy)
    unfold M5.HasCount
    rw [hb]
    exact le_eigDesc_region hI hM (fun _ => (hIm.submatrix Subtype.val).isHermitian) hsub hcnt
  obtain ⟨t, ht, hc1⟩ := hgood x
  have hmax : max (matOpNorm (block Y x x)) (matOpNorm (block (matImPart Y) x x)⁻¹) ≤ J ^ γ := by
    rw [← hu]
    exact le_of_not_gt fun h => hsite x t ⟨ht, hc1, h⟩
  refine ⟨fun y => ?_, ?_⟩
  · rcases eq_or_ne x y with rfl | hxy
    · exact (le_max_left _ _).trans hmax
    obtain ⟨t', ht', hc2⟩ := hgood y
    rw [← hu]
    exact le_of_not_gt fun h => hpair x y t t' ⟨hxy, ht, ht', hc1, hc2, h⟩
  · rw [Real.rpow_neg hJ.le]
    exact QD.Lib.DiagonalBound.posSemidef_sub_of_norm_inv_le (hIm.submatrix fun i => (x, i)) (hinv x) (Real.rpow_pos_of_pos hJ _)
      ((le_max_right _ _).trans hmax)

lemma measure_iUnion_le_ofReal {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ι → Set Ω} {e : ℝ}
    (h : ∀ i, P (f i) ≤ ENNReal.ofReal e) : P (⋃ i, f i) ≤ ENNReal.ofReal (Fintype.card ι * e) := by
  refine (measure_iUnion_fintype_le P f).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- There are at most `e^{6Nr}` candidates (proof of Lemma 14.9). -/
lemma card_cand_le (N r : ℕ) : (Fintype.card (Cand N r) : ℝ) ≤ Real.exp (6 * N * r) := by
  have h : ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (2 * r) := by
    push_cast
    exact Real.add_one_le_exp _
  have e : Fintype.card (Cand N r) = (2 * r + 1) ^ (3 * N) := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]
  rw [e, Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The sums over the regions: with `12Nr + 2CM·250N(1+r) ≤ Mu/16` the site and the pair events cost `e^{-Mu/16}` each. -/
lemma region_sums {C u : ℝ} (hC : 0 ≤ C)
    (hcost : 12 * N * r + 2 * C * (M * (250 * N * (1 + r))) ≤ M * u / 16) :
    Fintype.card (Cand N r) * Real.exp (C * (M * (250 * N * (1 + r))) - M * u / 8) ≤ Real.exp (-(M * u / 16)) ∧
      Fintype.card (Cand N r) * (Fintype.card (Cand N r) *
        Real.exp (C * (M * (250 * N * (1 + r)) + M * (250 * N * (1 + r))) - M * u / 8)) ≤ Real.exp (-(M * u / 16)) := by
  have hTe := card_cand_le N r
  set T : ℝ := (Fintype.card (Cand N r) : ℝ) with hT
  set K : ℝ := 250 * N * (1 + r) with hK
  have hNr : 0 ≤ (N : ℝ) * r := by positivity
  have hCK : 0 ≤ C * (M * K) := mul_nonneg hC (by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_right hTe (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · refine (mul_le_mul hTe (mul_le_mul_of_nonneg_right hTe (Real.exp_pos _).le) (by positivity)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith

/-- The probabilities of the exceptional events (proof of Lemma 14.9): the failure of the count once per site,
and
`e^{-Mu/16}` once per site and once per pair of sites. -/
lemma union_bound (hI : QD.CauchyInterlacing.Stmt) (hn : 5 ≤ n) (hM : 1 ≤ M) (hN : 0 < N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Ω → Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ}
    (hHm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian) {z : ℂ} (hz : 0 < z.im) {b₀ u J γ lam C d : ℝ} (hJ : 0 < J)
    (hu : Real.exp (500 * u) = J ^ γ) (hb : Real.exp (-b₀) = lam) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hcost : 12 * N * r + 2 * C * (M * (250 * N * (1 + r))) ≤ M * u / 16)
    (hcount : ∀ x : cube o n, P {ω | NoCount N r M lam x (matResolvent (H ω) z)} ≤ ENNReal.ofReal d)
    (hsite : ∀ (x : cube o n) (Ωx : Finset (Fin 3 → ℤ)), M5.IsLocalRegion (cube o n) x.1 Ωx →
      (∀ᵐ H' ∂P.map H, IsUnit (block (matImPart (matResolvent H' z)) x x)) ∧
      P.map H {H' | M5.HasCount (Ωx.subtype (· ∈ cube o n)) b₀ (matResolvent H' z) ∧
          Real.exp (500 * u) < max (matOpNorm (block (matResolvent H' z) x x))
            (matOpNorm (block (matImPart (matResolvent H' z)) x x)⁻¹)} ≤
        ENNReal.ofReal (Real.exp (C * (M * Ωx.card) - M * u / 8)))
    (hpair : ∀ (x y : cube o n) (Ωx Ωy : Finset (Fin 3 → ℤ)), x ≠ y → M5.IsLocalRegion (cube o n) x.1 Ωx →
      M5.IsLocalRegion (cube o n) y.1 Ωy →
      P.map H {H' | M5.HasCount (Ωx.subtype (· ∈ cube o n)) b₀ (matResolvent H' z) ∧
          M5.HasCount (Ωy.subtype (· ∈ cube o n)) b₀ (matResolvent H' z) ∧
          Real.exp (500 * u) < matOpNorm (block (matResolvent H' z) x y)} ≤
        ENNReal.ofReal (Real.exp (C * (M * Ωx.card + M * Ωy.card) - M * u / 8))) :
    P {ω | ¬ ∀ x : cube o n, (∀ y : cube o n, matOpNorm (block (matResolvent (H ω) z) x y) ≤ J ^ γ) ∧
        (block (matImPart (matResolvent (H ω) z)) x x - ((J ^ (-γ) : ℝ) : ℂ) • 1).PosSemidef} ≤
      ENNReal.ofReal ((n : ℝ) ^ 3 * (d + Real.exp (-(M * u / 16)) + (n : ℝ) ^ 3 * Real.exp (-(M * u / 16)))) := by
  have hpull : ∀ (B : Set (Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ)) {T : Set Ω}, T ⊆ H ⁻¹' B →
      P T ≤ P.map H B := fun B T hT => (measure_mono hT).trans (Measure.le_map_apply hHm.aemeasurable B)
  have hcardK : ∀ (x : cube o n) (t : Cand N r), ((region o n x.1 t).card : ℝ) ≤ 250 * N * (1 + r) := fun x t => by
    exact_mod_cast card_region_le o n x.1 t
  have hloc : ∀ (x : cube o n) (t : Cand N r), (∀ i, site x.1 t i ∈ cube o n) →
      M5.IsLocalRegion (cube o n) x.1 (region o n x.1 t) := fun x t ht => isLocalRegion_region hn hN x.2 ht
  set Y := fun ω => matResolvent (H ω) z with hY
  set Bn : cube o n → Set Ω := fun x => {ω | ¬ IsUnit (block (matImPart (Y ω)) x x)} with hBn
  have hPn : ∀ x, P (Bn x) = 0 := by
    intro x
    obtain ⟨t, ht, -⟩ := exists_cand (N := N) (r := r) hn x.1 {x} (Finset.singleton_nonempty x)
      (by rw [Finset.card_singleton]; exact hN) (fun y hy => by
        rw [Finset.mem_singleton.1 hy, QD.Lib.Walk.supDist_self]
        exact Nat.zero_le _)
    have h0 := ae_iff.1 (hsite x _ (hloc x t ht)).1
    exact nonpos_iff_eq_zero.1 ((hpull _ fun ω hω => hω).trans h0.le)
  have hPs : ∀ x (t : Cand N r), P {ω | SiteBad b₀ u x t (Y ω)} ≤
      ENNReal.ofReal (Real.exp (C * (M * (250 * N * (1 + r))) - M * u / 8)) := by
    intro x t
    by_cases ht : ∀ i, site x.1 t i ∈ cube o n
    · refine (hpull _ fun ω hω => ?_).trans ((hsite x _ (hloc x t ht)).2.trans (ENNReal.ofReal_le_ofReal ?_))
      · exact hω.2
      · have := hcardK x t
        gcongr
    · have : {ω | SiteBad b₀ u x t (Y ω)} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => ht hω.1
      rw [this, measure_empty]
      exact zero_le
  have hPp : ∀ x y (t t' : Cand N r), P {ω | PairBad b₀ u x y t t' (Y ω)} ≤
      ENNReal.ofReal (Real.exp (C * (M * (250 * N * (1 + r)) + M * (250 * N * (1 + r))) - M * u / 8)) := by
    intro x y t t'
    by_cases h : x ≠ y ∧ (∀ i, site x.1 t i ∈ cube o n) ∧ (∀ i, site y.1 t' i ∈ cube o n)
    · obtain ⟨hxy, ht, ht'⟩ := h
      refine (hpull _ fun ω hω => ?_).trans ((hpair x y _ _ hxy (hloc x t ht) (hloc y t' ht')).trans
        (ENNReal.ofReal_le_ofReal ?_))
      · exact hω.2.2.2
      · have h1 := hcardK x t
        have h2 := hcardK y t'
        gcongr
    · have : {ω | PairBad b₀ u x y t t' (Y ω)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => h ⟨hω.1, hω.2.1, hω.2.2.1⟩
      rw [this, measure_empty]
      exact zero_le
  obtain ⟨hs, hp⟩ := region_sums (M := M) hC hcost
  set q : ℝ := Real.exp (-(M * u / 16)) with hq
  set V : ℝ := (n : ℝ) ^ 3 with hV
  have hVc : (Fintype.card (cube o n) : ℝ) = V := by
    rw [hV, Fintype.card_coe, QD.Lib.PersistShared.card_cube ⟨o, rfl⟩, Nat.cast_pow]
  set F : cube o n → Set Ω := fun x => {ω | NoCount N r M lam x (Y ω)} ∪ Bn x ∪
    (⋃ t : Cand N r, {ω | SiteBad b₀ u x t (Y ω)}) ∪
    ⋃ y, ⋃ t : Cand N r, ⋃ t' : Cand N r, {ω | PairBad b₀ u x y t t' (Y ω)} with hF
  have hPF : ∀ x, P (F x) ≤ ENNReal.ofReal (d + q + V * q) := by
    intro x
    have h1 : P (⋃ t : Cand N r, {ω | SiteBad b₀ u x t (Y ω)}) ≤ ENNReal.ofReal q :=
      (measure_iUnion_le_ofReal (hPs x)).trans (ENNReal.ofReal_le_ofReal hs)
    have h2 : P (⋃ y, ⋃ t : Cand N r, ⋃ t' : Cand N r, {ω | PairBad b₀ u x y t t' (Y ω)}) ≤
        ENNReal.ofReal (V * q) := by
      rw [← hVc]
      exact measure_iUnion_le_ofReal fun y => (measure_iUnion_le_ofReal fun t =>
        measure_iUnion_le_ofReal (hPp x y t)).trans (ENNReal.ofReal_le_ofReal hp)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hV0 : 0 ≤ V := by positivity
    rw [ENNReal.ofReal_add (add_nonneg hd hq0) (mul_nonneg hV0 hq0), ENNReal.ofReal_add hd hq0]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ h1)) h2)
    refine (measure_union_le _ _).trans ?_
    rw [hPn x, add_zero]
    exact hcount x
  refine (measure_mono (t := ⋃ x, F x) fun ω hω => ?_).trans
    ((measure_iUnion_le_ofReal hPF).trans (le_of_eq (by rw [hVc])))
  by_contra hF'
  have hx : ∀ x, ω ∉ F x := fun x h => hF' (Set.mem_iUnion.2 ⟨x, h⟩)
  refine hω fun x => bounds_of_good hI hn hM (hH ω) hz hJ hu hb (N := N) (r := r)
    (fun x h => hx x (Or.inl (Or.inl (Or.inl h)))) (fun x => not_not.1 fun h => hx x (Or.inl (Or.inl (Or.inr h))))
    (fun x t h => hx x (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨t, h⟩))))
    (fun x y t t' h => hx x (Or.inr (Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨t', h⟩⟩⟩))) x

end Events

/-! ### The scalar estimates -/

/-- `c_rad` small: the regions and their number cost at most `Mu/16` (proof of Lemma 14.9). -/
lemma cost_le {N r : ℕ} {C M γ cR lJ : ℝ} (hC : 0 < C) (hM : 1 ≤ M) (hγ : 0 < γ)
    (hlJ : 10 ^ 7 * (C + 1) * (N + 1) / γ ≤ lJ) (hr : (r : ℝ) ≤ cR * lJ)
    (hcR : cR ≤ γ / (10 ^ 7 * (C + 1) * (N + 1))) :
    12 * N * r + 2 * C * (M * (250 * N * (1 + r))) ≤ M * (γ * lJ / 500) / 16 := by
  set D : ℝ := 10 ^ 7 * (C + 1) * (N + 1) with hD
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hD0 : 0 < D := by positivity
  have h1 : D ≤ lJ * γ := (div_le_iff₀ hγ).1 hlJ
  have hlJ0 : 0 ≤ lJ := le_trans (by positivity) hlJ
  have h2 : (r : ℝ) * D ≤ γ * lJ := by
    have := hr.trans (mul_le_mul_of_nonneg_right hcR hlJ0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0] at this
    exact this
  have hK : (N : ℝ) * (12 + 500 * C) * 20000 ≤ D := by
    rw [hD]
    nlinarith [mul_nonneg hC.le hN]
  have h3 : (N : ℝ) * (12 + 500 * C) * r * 20000 ≤ γ * lJ := by
    refine le_trans ?_ h2
    have := mul_le_mul_of_nonneg_left hK hr0
    linarith
  have h4 : (N : ℝ) * (500 * C) * 20000 ≤ γ * lJ := by
    have : (N : ℝ) * (500 * C) * 20000 ≤ D := le_trans (by nlinarith) hK
    linarith
  have h5 : 12 * (N : ℝ) * r ≤ M * (12 * N * r) := le_mul_of_one_le_left (by positivity) hM
  have h6 := mul_le_mul_of_nonneg_left h3 (le_trans zero_le_one hM)
  have h7 := mul_le_mul_of_nonneg_left h4 (le_trans zero_le_one hM)
  have h8 : 0 ≤ M * (γ * lJ) := mul_nonneg (le_trans zero_le_one hM) (mul_nonneg hγ.le hlJ0)
  linarith

/-- The radius `⌊c_rad log J/log(eM)⌋` is at most `c_rad log J`. -/
lemma countRadius_le {cRad J : ℝ} {M : ℕ} (hc : 0 ≤ cRad) (hl : 0 ≤ Real.log J) (hM : 1 ≤ M) :
    (countRadius cRad J M : ℝ) ≤ cRad * Real.log J := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 1 ≤ Real.log (Real.exp 1 * M) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hMr]
  have h0 : 0 ≤ cRad * Real.log J := mul_nonneg hc hl
  exact (Nat.floor_le (div_nonneg h0 (le_trans zero_le_one hlog))).trans (div_le_self h0 hlog)

/-- The scalar shift is an upper parameter of modulus at most four (proof of Lemma 14.9). -/
lemma shift_facts {J E : ℝ} (hJ : 0 < J) (hlJ : 1 ≤ Real.log J) (hE : |E| ≤ 3) :
    0 < (scalarShift J E).im ∧ ‖scalarShift J E‖ ≤ 4 := by
  set w : ℂ := (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) with hw
  have h10 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ _
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ _
  have hhalf : ∀ k : ℝ, 2 ≤ k → J ^ (-k) ≤ 1 / 2 := fun k hk => by
    have h1 : 1 ≤ Real.log J * k := by nlinarith
    rw [Real.rpow_def_of_pos hJ, mul_neg, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (Real.log J * k)])
  have hwim : w.im = J ^ (-10 : ℝ) := by
    simp only [hw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
  have hw0 : 0 < w.im := hwim ▸ h10
  have hm := QD.Lib.PropagationShared.im_scStieltjes_pos' hw0
  have hm1 := (QD.Lib.Semicircle.scStieltjes_equation hw0).2
  have e : scalarShift J E = w + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes w := rfl
  rw [e]
  constructor
  · rw [Complex.add_im, Complex.im_ofReal_mul]
    exact add_pos hw0 (mul_pos h2 hm)
  · have hwn : ‖w‖ ≤ 3 + 1 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rwa [Complex.norm_real]
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h10.le]
        exact hhalf 10 (by norm_num)
    have hmn : ‖((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
      exact (mul_le_of_le_one_right h2.le hm1.le).trans (hhalf 2 le_rfl)
    exact (norm_add_le _ _).trans (by linarith)

/-- The energies of `I_j` are at most `3` in modulus for large `M`. -/
lemma energy_le {M j : ℕ} {a b E B Cbulk : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hB : 2 ≤ B) (hC : 0 ≤ Cbulk)
    (hM : Cbulk + 1 ≤ (M : ℝ) ^ Numbers.lengthExp) (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk j) : |E| ≤ 3 := by
  set t := (M : ℝ) ^ Numbers.lengthExp with ht
  have h1 : Real.exp t ^ (-2 : ℝ) * (2 * Cbulk + 2) ≤ 1 := by
    rw [← Real.exp_mul, mul_neg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    linarith [Real.add_one_le_exp (t * 2)]
  have h0 : 0 ≤ Real.exp t ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  have h2 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC j (by rw [← ht]; nlinarith)
  have h3 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := 2) hab
    (fun x hx => abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hE
  rw [← ht] at h2
  nlinarith

/-- The sum of the exceptions is at most `8J^{240-D₁} + 72J^{480-cM}` (proof of Lemma 14.9). -/
lemma total_le {J V D c q : ℝ} (hJ : 1 ≤ J) (hV0 : 0 ≤ V) (hV : V ≤ 8 * J ^ (240 : ℝ)) (hq : q = J ^ (-c)) :
    V * (J ^ (-D) + q + V * q) ≤ 8 * J ^ (240 - D) + 72 * J ^ (480 - c) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h240 : J ^ (240 : ℝ) ≤ J ^ (240 : ℝ) * J ^ (240 : ℝ) :=
    le_mul_of_one_le_right (Real.rpow_nonneg hJ0.le _) (Real.one_le_rpow hJ (by norm_num))
  have e1 : J ^ (240 - D) = J ^ (240 : ℝ) * J ^ (-D) := by rw [sub_eq_add_neg, Real.rpow_add hJ0]
  have e2 : J ^ (480 - c) = J ^ (240 : ℝ) * J ^ (240 : ℝ) * q := by
    rw [hq, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0, sub_eq_add_neg]
    norm_num
  have hJD : 0 ≤ J ^ (-D) := Real.rpow_nonneg hJ0.le _
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg hJ0.le _
  have hA0 : 0 ≤ J ^ (240 : ℝ) := Real.rpow_nonneg hJ0.le _
  rw [e1, e2]
  generalize J ^ (240 : ℝ) = A at h240 hV hA0 ⊢
  generalize J ^ (-D) = d at hJD ⊢
  have m1 := mul_le_mul_of_nonneg_right hV hJD
  have m2 := mul_le_mul_of_nonneg_right hV hq0
  have m3 := mul_le_mul_of_nonneg_right (mul_le_mul hV hV hV0 (mul_nonneg (by norm_num) hA0)) hq0
  have m4 := mul_le_mul_of_nonneg_right h240 hq0
  linear_combination m1 + m2 + m3 + 8 * m4

/-! ### The bounds given the count -/

/-- The side `⌈J^{80}⌉` of the prescribed cube. -/
lemma prescribedSide_bounds {J : ℝ} (hJ : 1 ≤ J) : J ^ (80 : ℝ) ≤ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ∧
    (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ≤ 2 * J ^ (80 : ℝ) ∧ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ≤ 3 * J ^ (100 : ℝ) := by
  have h801 : (1 : ℝ) ≤ J ^ (80 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have h2 : (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ≤ 2 * J ^ (80 : ℝ) := by
    have := Nat.ceil_lt_add_one (le_trans zero_le_one h801)
    linarith
  have h := Real.rpow_le_rpow_of_exponent_le hJ (show (80 : ℝ) ≤ 100 by norm_num)
  exact ⟨Nat.le_ceil _, h2, by linarith⟩

/-- **The bounds (14.10) given the count at every site** (proof of Lemma 14.9), with the constant `C` of
Proposition 9.2 at the scalar shift. -/
lemma exists_prob_le (h5 : QD.M5Directions.Stmt) (hI : QD.CauchyInterlacing.Stmt) {cstar : ℝ} (hcs : 0 < cstar)
    (hcs12 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b Cbulk B γ ν cR D : ℝ) (N : ℕ), -2 < a → a ≤ b → b < 2 → 0 ≤ Cbulk → 2 ≤ B → 0 < γ →
      0 < ν → ν ≤ γ / 500 → 0 ≤ cR → cR ≤ γ / (10 ^ 7 * (C + 1) * (N + 1)) → 0 < N →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ (j : ℕ) (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (o : Fin 3 → ℤ) (E : ℝ), E ∈ intervalJ (Set.Icc a b) M B Cbulk j →
      let J := lengthJ M B j
      let H := fun ω => hermitianBM (walkMatrix c (cube o ⌈J ^ (80 : ℝ)⌉₊)) W (timeOf J).toNNReal ω
      (∀ x : cube o ⌈J ^ (80 : ℝ)⌉₊,
        P {ω | NoCount N (countRadius cR J M) M (J ^ (-ν)) x (matResolvent (H ω) (scalarShift J E))} ≤
          ENNReal.ofReal (J ^ (-D))) →
      P {ω | ¬ ∀ x : cube o ⌈J ^ (80 : ℝ)⌉₊,
          (∀ y, matOpNorm (block (scalarResolvent J E (H ω)) x y) ≤ J ^ γ) ∧
          (block (matImPart (scalarResolvent J E (H ω))) x x - ((J ^ (-γ) : ℝ) : ℂ) • 1).PosSemidef} ≤
        ENNReal.ofReal (8 * J ^ (240 - D) + 72 * J ^ (480 - γ / 8000 * M)) := by
  obtain ⟨C, hC, Mg, h5'⟩ := h5 (cstar / 2) 1 4 (by linarith) (by linarith)
  refine ⟨C, hC, fun a b Cbulk B γ ν cR D N ha hab hb hCbulk0 hB hγ hνs hν hcR0 hrad hN1 => ?_⟩
  set L : ℝ := max (1 / ν) (max 1 (10 ^ 7 * (C + 1) * (N + 1) / γ)) with hL
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1
    ((((tendsto_rpow_atTop (show (0 : ℝ) < Numbers.lengthExp by norm_num [Numbers.lengthExp])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (Cbulk + 1)).and
      (QD.Lib.LengthLarge.eventually_forall_lengthJ (show 1 ≤ B by linarith)
        (Real.tendsto_log_atTop.eventually_ge_atTop L)))
  refine ⟨max Mg (max M₂ 1), fun M hM j c hc hdeg Ω mΩ P ℱ W hW o E hE => ?_⟩
  intro J H hPc
  have hMMg : Mg ≤ M := (le_max_left _ _).trans hM
  have hMM₂ : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  -- the length `J = J_j` is large
  have hlCb : Cbulk + 1 ≤ (M : ℝ) ^ Numbers.lengthExp := (hM₂ M hMM₂).1
  have hlJ : L ≤ Real.log J := (hM₂ M hMM₂).2 j
  have hJ1 : 1 ≤ J := (QD.Lib.BoundaryLevels.lengthJ_mono (show 1 ≤ B by linarith)).2 j
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hlν : 1 / ν ≤ Real.log J := (le_max_left _ _).trans hlJ
  have hl1 : 1 ≤ Real.log J := (le_max_left _ _).trans ((le_max_right _ _).trans hlJ)
  have hlD : 10 ^ 7 * (C + 1) * (N + 1) / γ ≤ Real.log J := (le_max_right _ _).trans ((le_max_right _ _).trans hlJ)
  have hJ2 : 2 ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [Real.exp_log hJ0] at this
    linarith
  -- the cube of side `⌈J^{80}⌉`
  obtain ⟨h80, hn2, -⟩ := prescribedSide_bounds hJ1
  set n : ℕ := ⌈J ^ (80 : ℝ)⌉₊ with hn
  have hn5 : 5 ≤ n := by
    have h : J ^ (3 : ℝ) ≤ J ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have h8 : (2 : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ zero_le_two hJ2 3
    have : (5 : ℝ) ≤ n := le_trans (by norm_num) (h8.trans (h.trans h80))
    exact_mod_cast this
  -- the scalar shift and the law of the input `H^Λ_{s_J}`
  obtain ⟨hzim, hzn⟩ := shift_facts hJ0 hl1 (energy_le ha hab hb hB hCbulk0 hlCb hE)
  have hτ : J ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos hJ0, mul_neg, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (Real.log J * 2)])
  have hτ0 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
  set s : ℝ≥0 := (timeOf J).toNNReal with hs
  have hsv : (s : ℝ) = timeOf J := Real.coe_toNNReal _ (by rw [timeOf]; linarith)
  have hshalf : 1 / 2 ≤ (s : ℝ) := by rw [hsv, timeOf]; linarith
  have hs1 : (s : ℝ) ≤ 1 := by rw [hsv, timeOf]; linarith
  have hc0 : ∀ x i, 0 ≤ c x i := fun x i => hcs.le.trans (hc x i)
  set S := walkMatrix c (cube o n) with hS
  obtain ⟨hHm, hmap⟩ := QD.Lib.CubeLaw.map_hermitianBM hW S (QD.Lib.Walk.walkMatrix_symm)
    (fun x y => QD.Lib.CubeLaw.walk_far c hc0 hdeg) s
  have hlaw : M5.IsBlockGaussianLaw (nnGraph (cube o n)) (cstar / 2) 1 M
      (P.map fun ω => hermitianBM S W s ω) := by
    rw [hmap, show cstar / 2 = 1 / 2 * cstar by ring]
    exact QD.Lib.CubeLaw.isBlockGaussianLaw_time hcs.le (by linarith) (by norm_num) hshalf hs1 c hc hdeg
  -- the parameters `b₀ = ν_* log J` and `b = u = γ log J/500`
  set u : ℝ := γ * Real.log J / 500 with hu
  set b₀ : ℝ := ν * Real.log J with hb₀
  have hb1 : 1 ≤ b₀ := by
    rw [div_le_iff₀ hνs] at hlν
    linarith
  have hbu : b₀ ≤ u := by
    have := mul_le_mul_of_nonneg_right hν (le_trans zero_le_one hl1)
    rw [hu, hb₀]
    linarith
  have hM5 := h5' M hMMg n (cube o n) ⟨o, rfl⟩ _ hlaw _ hzim hzn b₀ u hb1 hbu
  have eu : Real.exp (500 * u) = J ^ γ := by
    rw [Real.rpow_def_of_pos hJ0, hu]
    ring_nf
  have eb : Real.exp (-b₀) = J ^ (-ν) := by
    rw [Real.rpow_def_of_pos hJ0, hb₀]
    ring_nf
  have hcost := cost_le (N := N) (r := countRadius cR J M) (M := (M : ℝ)) hC (by exact_mod_cast hM1) hγ hlD
    (countRadius_le hcR0 (le_trans zero_le_one hl1) hM1) hrad
  rw [← hu] at hcost
  refine (union_bound hI hn5 hM1 hN1 hHm (fun ω => QD.Lib.M6Path.isHermitian_input S _) hzim hJ0 eu eb hC.le
    (Real.rpow_nonneg hJ0.le _) hcost hPc hM5.1 hM5.2).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the number of sites
  have hV8 : (n : ℝ) ^ 3 ≤ 8 * J ^ (240 : ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 3
    have hpow : ∀ k : ℕ, J ^ (k : ℝ) = J ^ k := fun k => Real.rpow_natCast J k
    rw [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, hpow, mul_pow, ← pow_mul] at h
    rw [show (240 : ℝ) = ((240 : ℕ) : ℝ) by norm_num, hpow]
    exact h.trans (le_of_eq (by norm_num))
  refine total_le hJ1 (by positivity) hV8 ?_
  rw [Real.rpow_def_of_pos hJ0, hu]
  ring_nf

end QD.Lib.DirectionsCore
