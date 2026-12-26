module

public import QD.Proofs.M5Directions.Step4
public import QD.Proofs.M5Directions.Arith

/-!
# (9.5): Steps 1-5 at a site

proof of Proposition 9.2. On the triples of `Ω_x`: the diagonal test bounds `‖𝒴ₓₓ‖` (Step 3); the tests with `x`
deleted bound the blocks of `𝒴^{(x)}` among the neighbours of `x`; the Gaussian tail bounds the blocks of `H'` at `x`; the count
on three neighbours of `x` survives the deletion of `x` (Lemma 9.11) and Step 4 bounds the least direction of `Mₓ`; Step 5
then bounds `‖((Im 𝒴)ₓₓ)⁻¹‖`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M5Directions

open QD.Lib.ImaginaryTools QD.Lib.GaussMatrix

/-- The matrices where the structural facts of the law hold: Hermitian, and no hopping from `x` outside its neighbours. -/
def GoodAt {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (x : σ) (Nx : Finset σ) :
    Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
  {H | H.IsHermitian ∧ ∀ c : σ × Fin M, c.1 ≠ x → c.1 ∉ Nx → ∀ o, H c (x, o) = 0}

lemma law_goodAt_compl {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (s : σ → σ → ℝ) (hs : ∀ a b, s a b = s b a)
    (x : σ) (Nx : Finset σ) (hzero : ∀ y, y ≠ x → y ∉ Nx → s y x = 0) :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) (GoodAt x Nx)ᶜ = 0 := by
  have hm : MeasurableSet (GoodAt (M := M) x Nx) := by
    have h1 : MeasurableSet {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | H.IsHermitian} := by
      have : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => Hᴴ := by fun_prop
      exact (isClosed_eq this continuous_id).measurableSet
    have e : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | ∀ c : σ × Fin M, c.1 ≠ x → c.1 ∉ Nx → ∀ o, H c (x, o) = 0} =
        ⋂ c : σ × Fin M, ⋂ o : Fin M, {H | c.1 ≠ x → c.1 ∉ Nx → H c (x, o) = 0} := by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h c o h1 h2 => h c h1 h2 o, fun h c h1 h2 o => h c o h1 h2⟩
    have h2 : MeasurableSet (⋂ c : σ × Fin M, ⋂ o : Fin M,
        {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | c.1 ≠ x → c.1 ∉ Nx → H c (x, o) = 0}) := by
      refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun o => ?_
      by_cases hc : c.1 ≠ x ∧ c.1 ∉ Nx
      · have : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | c.1 ≠ x → c.1 ∉ Nx → H c (x, o) = 0} =
            {H | H c (x, o) = 0} := by ext H; simp [hc.1, hc.2]
        rw [this]
        have hc : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => H c (x, o) := by fun_prop
        exact measurableSet_eq_fun hc.measurable measurable_const
      · have : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | c.1 ≠ x → c.1 ∉ Nx → H c (x, o) = 0} = Set.univ := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro h1 h2
          exact absurd ⟨h1, h2⟩ hc
        rw [this]
        exact MeasurableSet.univ
    rw [← e] at h2
    exact h1.inter h2
  rw [gaussMatLaw, Measure.map_apply (continuous_gauss _).measurable hm.compl]
  have : gaussMatOfNoise (fun a b : σ × Fin M => s a.1 b.1) ⁻¹' (GoodAt x Nx)ᶜ = ∅ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    refine ⟨gauss_isHermitian (fun a b => hs _ _) g, fun c h1 h2 o => ?_⟩
    simp [gaussMatOfNoise, hzero _ h1 h2]
  rw [this, measure_empty]

/-- A count of `M` eigenvalues `≥ τ` of the positive matrix `Mₓ` gives the form bound `Mₓ ⪰ τ`. -/
lemma form_of_full_count {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.IsHermitian)
    (hpos : ∀ w, 0 ≤ (star w ⬝ᵥ (P *ᵥ w)).re) {τ : ℝ} (h : M ≤ eigCountAtLeast P τ) (u : Fin M → ℂ) :
    τ * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (P *ᵥ u)).re := by
  obtain ⟨V, hV, d, hd, hCV⟩ := exists_frame_of_count hP h
  have h1 := form_ge_of_frame hP hpos hV hd hCV u
  have hV' : Vᴴᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hV
  have h2 := nsq_mulVec_of_isometry hV' u
  rw [nsq_eq_re, nsq_eq_re] at h2
  rwa [h2] at h1

/-- The block test event of Step 3 (`D` deleted, counts on `𝒜₁, 𝒜₂`). -/
def evBlock {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (z : ℂ) (b : ℝ) (D A₁ A₂ : Finset σ) (y y' : σ) (T : ℝ) :
    Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
  {H | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
    8 * T < matOpNorm (block (matResolvent (decouple H (orbitalsOf M D)) z) y y')}

/-- The Gaussian tail event of a block of `H'`. -/
def evTail {σ : Type} {M : ℕ} (y x : σ) (L : ℝ) : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
  {H | L < matOpNorm (block H y x)}

/-- The event of Step 4. -/
def evStep4 {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (z : ℂ) (x : σ) (Nx : Finset σ) (q : ℕ) (t τ L : ℝ) :
    Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
  {H | q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H (orbitalsOf M {x})) z)) (orbitalsOf M Nx)) t ∧
    (∀ y ∈ Nx, matOpNorm (block H y x) ≤ L) ∧ eigCountAtLeast (Mx H x z) τ < M}

/-- All exceptional events at `x`. -/
def siteBad {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (z : ℂ) (b : ℝ) (x : σ) (Nx Txx : Finset σ)
    (Ty : σ → Finset σ) : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
  (GoodAt x Nx)ᶜ ∪ evBlock z b ∅ Txx Txx x x (Real.exp (120 * b)) ∪
    (⋃ p ∈ Nx ×ˢ Nx, evBlock z b {x} (Ty p.1) (Ty p.2) p.1 p.2 (Real.exp (120 * b))) ∪
    (⋃ y ∈ insert x Nx, evTail y x (Real.exp b)) ∪
    evStep4 z x Nx (⌈(9 / 4 : ℝ) * M⌉₊ - M) (Real.exp (-(100 * b))) (Real.exp (-(140 * b))) (Real.exp b)

lemma q_bounds {M : ℕ} (hM : 1 ≤ M) : 5 / 4 * (M : ℝ) ≤ ((⌈(9 / 4 : ℝ) * M⌉₊ - M : ℕ) : ℝ) ∧
    1 ≤ ⌈(9 / 4 : ℝ) * M⌉₊ - M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (9 / 4 : ℝ) * M ≤ ⌈(9 / 4 : ℝ) * M⌉₊ := Nat.le_ceil _
  have h2 : M ≤ ⌈(9 / 4 : ℝ) * M⌉₊ := by
    have : (M : ℝ) ≤ ⌈(9 / 4 : ℝ) * M⌉₊ := by linarith
    exact_mod_cast this
  have h3 : 5 / 4 * (M : ℝ) ≤ ((⌈(9 / 4 : ℝ) * M⌉₊ - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2]
    linarith
  refine ⟨h3, ?_⟩
  have : (1 : ℝ) ≤ ((⌈(9 / 4 : ℝ) * M⌉₊ - M : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- A union of five exceptional events. -/
lemma union_five_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι₁ ι₂ : Type*} (B E1 E4 : Set X)
    (P : Finset ι₁) (E2 : ι₁ → Set X) (Y : Finset ι₂) (E3 : ι₂ → Set X) {β N : ℝ} (hβ : 0 ≤ β) (hN : 0 ≤ N)
    (h0 : μ B = 0) (h1 : μ E1 ≤ ENNReal.ofReal β) (h2 : ∀ p ∈ P, μ (E2 p) ≤ ENNReal.ofReal β)
    (h3 : ∀ y ∈ Y, μ (E3 y) ≤ ENNReal.ofReal β) (h4 : μ E4 ≤ ENNReal.ofReal β) (hP : (P.card : ℝ) ≤ N ^ 2)
    (hY : (Y.card : ℝ) ≤ N + 1) :
    μ (B ∪ E1 ∪ (⋃ p ∈ P, E2 p) ∪ (⋃ y ∈ Y, E3 y) ∪ E4) ≤ ENNReal.ofReal ((N + 2) ^ 2 * β) := by
  have hs2 : μ (⋃ p ∈ P, E2 p) ≤ ENNReal.ofReal (N ^ 2 * β) :=
    (measure_biUnion_finset_le _ _).trans ((sum_le_ofReal h2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hP hβ)))
  have hs3 : μ (⋃ y ∈ Y, E3 y) ≤ ENNReal.ofReal ((N + 1) * β) :=
    (measure_biUnion_finset_le _ _).trans ((sum_le_ofReal h3).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hY hβ)))
  refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  rw [h0, zero_add]
  calc _ ≤ ENNReal.ofReal β + ENNReal.ofReal (N ^ 2 * β) + ENNReal.ofReal ((N + 1) * β) + ENNReal.ofReal β :=
        add_le_add (add_le_add (add_le_add h1 hs2) hs3) h4
    _ = ENNReal.ofReal (β + N ^ 2 * β + (N + 1) * β + β) := by
        rw [← ENNReal.ofReal_add hβ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hβ]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

lemma sum_arith {M : ℕ} (hM : 1 ≤ M) {b N : ℝ} (hb0 : 0 ≤ b) (hN0 : 0 ≤ N) (hNb : N ≤ b) :
    (N + 2) ^ 2 * Real.exp (19 * M - 4 * M * b) ≤ Real.exp (23 * M - M * b) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : N + 2 ≤ Real.exp (b + 2) := by linarith [Real.add_one_le_exp (b + 2)]
  have h2 : (N + 2) ^ 2 ≤ Real.exp (2 * b + 4) := by
    calc (N + 2) ^ 2 ≤ Real.exp (b + 2) ^ 2 := by gcongr
      _ = Real.exp (2 * b + 4) := by rw [← Real.exp_nat_mul]; ring_nf
  calc (N + 2) ^ 2 * Real.exp (19 * M - 4 * M * b) ≤ Real.exp (2 * b + 4) * Real.exp (19 * M - 4 * M * b) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (2 * b + 4 + (19 * M - 4 * M * b)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **Steps 3-4**: the exceptional events at `x` have probability at most `exp(23M - Mb)`. -/
theorem site_events (hD : QD.M5Deletion.Stmt) (hN : QD.M2NetsClaim.Stmt) (hB : QD.M5BallClaim.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (hM : 20 ≤ M)
    (s : σ → σ → ℝ) (hs : ∀ a b, s a b = s b a) {cg Cg : ℝ} (hcg : 0 < cg) (hCg : 0 < Cg)
    (hsV : ∀ p q, s p q ^ 2 ≤ Cg / M) {z : ℂ} (hz : 0 < z.im) {b : ℝ} (hb1 : 1 ≤ b) (hbC : 160 * Cg ≤ b)
    (hbl2 : Real.log (2 * Real.exp 1 / cg) ≤ 10 * b) (hbl4 : Real.log (4 * Real.exp 1 / cg) ≤ b)
    (x : σ) (Nx Txx : Finset σ) (Ty : σ → Finset σ) (hxN : x ∉ Nx) (hNb : (Nx.card : ℝ) ≤ b)
    (hzero : ∀ y, y ≠ x → y ∉ Nx → s y x = 0) (hcs : ∀ y ∈ Nx, cg / M ≤ s y x ^ 2)
    (hTxx : ∀ w ∈ Txx, cg / M ≤ s w x ^ 2) (hTy : ∀ y ∈ Nx, ∀ w ∈ Ty y, cg / M ≤ s w y ^ 2 ∧ w ≠ x) :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) (siteBad z b x Nx Txx Ty) ≤
      ENNReal.ofReal (Real.exp (23 * M - M * b)) := by
  have hb0 : 0 ≤ b := by linarith
  have hMr : (20 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hqM, hq1⟩ := q_bounds (M := M) (by omega)
  have hT20 : Real.exp (20 * b) ≤ Real.exp (-(100 * b)) * Real.exp (120 * b) := by
    rw [← Real.exp_add]; exact le_of_eq (by ring_nf)
  obtain ⟨hsm, hβ3⟩ := step3_arith hcg (by omega : 2 ≤ M) hb0 hbl2 hT20
  have hβ5 : Real.exp (19 * M - 5 * M * b) ≤ Real.exp (19 * M - 4 * M * b) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hc : 0 < cg / M := by positivity
  refine (union_five_le _ _ _ _ _ _ _ _ (Real.exp_pos _).le (Nat.cast_nonneg Nx.card)
    (law_goodAt_compl s hs x Nx hzero) ?_ ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal (sum_arith (by omega) hb0 (Nat.cast_nonneg _) hNb))
  · exact (block_bound hD hB hI hN s hs hz (by omega) ∅ (by simp) (Finset.notMem_empty x) (Finset.notMem_empty x)
      (fun _ _ => Finset.notMem_empty _) (fun _ _ => Finset.notMem_empty _) hc hTxx hTxx (Real.exp_pos _) hsm).trans
      (ENNReal.ofReal_le_ofReal (hβ3.trans hβ5))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hx1 : p.1 ∉ ({x} : Finset σ) := fun h => hxN (by rw [Finset.mem_singleton] at h; exact h ▸ hp1)
    have hx2 : p.2 ∉ ({x} : Finset σ) := fun h => hxN (by rw [Finset.mem_singleton] at h; exact h ▸ hp2)
    have hav : ∀ y ∈ Nx, ∀ w ∈ Ty y, w ∉ ({x} : Finset σ) := fun y hy w hw h =>
      (hTy y hy w hw).2 (Finset.mem_singleton.1 h)
    exact (block_bound hD hB hI hN s hs hz (by omega) {x} (by simp) hx1 hx2 (hav _ hp1) (hav _ hp2) hc
      (fun w hw => (hTy _ hp1 w hw).1) (fun w hw => (hTy _ hp2 w hw).1) (Real.exp_pos _) hsm).trans
      (ENNReal.ofReal_le_ofReal (hβ3.trans hβ5))
  · exact fun y _ => (block_tail hN s hs (by positivity : 0 < Cg / M) hsV x y (Real.exp_pos b).le).trans
      (ENNReal.ofReal_le_ofReal (tail_arith hCg (by omega) hb1 hbC))
  · exact (step4_bound hB hI hN s hs hz x Nx hxN hzero hc hcs hq1 (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_pos b).le (Real.exp_pos _) ((Real.exp_lt_exp.2 (show -(22 * b) < 0 by linarith)).trans_eq
        Real.exp_zero)).trans (ENNReal.ofReal_le_ofReal (step4_arith hcg (by omega) hb1 hNb hbl4 hqM))
  · rw [Finset.card_product, Nat.cast_mul, sq]
  · rw [Finset.card_insert_of_notMem hxN]
    push_cast
    exact le_rfl

/-- **Steps 3-5** off the exceptional events: both norms of (9.5) are at most `e^{500b}`. -/
theorem site_cover (hD : QD.M5Deletion.Stmt) (hI : QD.CauchyInterlacing.Stmt) {σ : Type} [Fintype σ]
    [DecidableEq σ] {M : ℕ} {z : ℂ} (hz : 0 < z.im) {Cz : ℝ} (hzC : ‖z‖ ≤ Cz) {b : ℝ} (hb1 : 1 ≤ b)
    (hblz : Real.log (16 * (10 + Cz) ^ 2) ≤ 112 * b) (x : σ) (Nx Txx T3 : Finset σ) (Ty : σ → Finset σ)
    (hxN : x ∉ Nx) (hNb : (Nx.card : ℝ) ≤ b) (hT3N : T3 ⊆ Nx) (H : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (hTxx : TripleCount z b H Txx) (hTy : ∀ y ∈ Nx, TripleCount z b H (Ty y)) (hT3 : TripleCount z b H T3)
    (hbad : H ∉ siteBad z b x Nx Txx Ty) :
    max (matOpNorm (block (matResolvent H z) x x)) (matOpNorm (block (matImPart (matResolvent H z)) x x)⁻¹) ≤
      Real.exp (500 * b) := by
  simp only [siteBad, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_not, exists_prop, not_exists,
    not_and] at hbad
  obtain ⟨⟨⟨⟨hgood, h1⟩, h2⟩, h3⟩, h4⟩ := hbad
  obtain ⟨hH, hHz⟩ := hgood
  have hYxx : matOpNorm (block (matResolvent H z) x x) ≤ 8 * Real.exp (120 * b) := by
    simp only [evBlock, Set.mem_ofPred_eq, decouple_empty, not_and, not_lt] at h1
    exact h1 hTxx hTxx
  have hYo : ∀ y ∈ Nx, ∀ y' ∈ Nx,
      matOpNorm (block (matResolvent (decouple H (orbitalsOf M {x})) z) y y') ≤ 8 * Real.exp (120 * b) := by
    intro y hy y' hy'
    have := h2 (y, y') (Finset.mem_product.2 ⟨hy, hy'⟩)
    simp only [evBlock, Set.mem_ofPred_eq, not_and, not_lt] at this
    exact this (hTy y hy) (hTy y' hy')
  have hHb : ∀ y ∈ insert x Nx, matOpNorm (block H y x) ≤ Real.exp b := fun y hy => by
    have := h3 y hy
    simp only [evTail, Set.mem_ofPred_eq, not_lt] at this
    exact this
  -- the surviving count
  have hcount : ⌈(9 / 4 : ℝ) * M⌉₊ - M ≤ eigCountAtLeast (compress (matImPart (matResolvent
      (decouple H (orbitalsOf M {x})) z)) (orbitalsOf M Nx)) (Real.exp (-(100 * b))) := by
    have hdel := deletion_count hD hI hH hz (orbitalsOf M T3) (orbitalsOf M {x}) hT3
    have hf : (orbitalsOf M T3).filter (· ∉ orbitalsOf M ({x} : Finset σ)) = orbitalsOf M T3 := by
      refine Finset.filter_true_of_mem fun a ha h => ?_
      have h1 := (Finset.mem_product.1 ha).1
      have h2 := (Finset.mem_product.1 h).1
      rw [Finset.mem_singleton] at h2
      exact hxN (h2 ▸ hT3N h1)
    have hi : orbitalsOf M T3 ∩ orbitalsOf M ({x} : Finset σ) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a ha => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ha
        have h1' := (Finset.mem_product.1 h1).1
        have h2' := (Finset.mem_product.1 h2).1
        rw [Finset.mem_singleton] at h2'
        exact hxN (h2' ▸ hT3N h1')
    rw [hf, hi, Finset.card_empty, add_zero, card_orbitalsOf, Finset.card_singleton, one_mul] at hdel
    have hmono := count_mono hI (isHermitian_matImPart (matResolvent (decouple H (orbitalsOf M {x})) z))
      (show orbitalsOf M T3 ⊆ orbitalsOf M Nx from Finset.product_subset_product_left hT3N) (Real.exp (-(100 * b)))
    omega
  have hMx : M ≤ eigCountAtLeast (Mx H x z) (Real.exp (-(140 * b))) := by
    by_contra hlt
    push Not at hlt
    exact h4 ⟨hcount, fun y hy => hHb y (Finset.mem_insert_of_mem hy), hlt⟩
  have hMxH : (Mx H x z).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_matImPart _)
  have hposM : ∀ w, 0 ≤ (star w ⬝ᵥ (Mx H x z *ᵥ w)).re := fun w => by
    rw [Mx, ← star_dot_mulVec, form_matImPart_resolvent (isHermitian_decouple hH _) hz, Complex.ofReal_re]
    positivity
  have hinv := schur_bound hH hz x Nx hHz (Real.exp_pos b) (by positivity) (Real.exp_pos _)
    hzC (hHb x (Finset.mem_insert_self _ _)) (fun y hy => hHb y (Finset.mem_insert_of_mem hy)) hYo
    (form_of_full_count hMxH hposM hMx)
  have hCz : 0 ≤ Cz := (norm_nonneg z).trans hzC
  have hsa := schur_arith hCz hb1 (Nat.cast_nonneg Nx.card) hNb hblz
  have h8 : 8 * Real.exp (120 * b) ≤ Real.exp (500 * b) := by
    have e : Real.exp (500 * b) = Real.exp (380 * b) * Real.exp (120 * b) := by rw [← Real.exp_add]; ring_nf
    rw [e]
    have : (8 : ℝ) ≤ Real.exp (380 * b) := by
      have := Real.add_one_le_exp (380 * b); linarith
    nlinarith [Real.exp_pos (120 * b)]
  exact max_le (hYxx.trans h8) (hinv.trans hsa)

end QD.M5Directions
