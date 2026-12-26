module

public import QD.Statements.M5.M5Triples
public import QD.Statements.M5.M5Minors
public import QD.Statements.M5.Paths
public import QD.Statements.M5.Products
public import QD.Statements.M5.M5PositiveClaim
public import QD.Statements.Background.CauchyInterlacing
public import QD.Lib.ImaginaryTools
public import QD.Lib.VarsigmaCont
public import QD.Lib.PosProducts
public import QD.Lib.GaussMatrix
public import QD.Lib.ItoTools
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of `QD.M5Triples.Stmt` (Lemma 9.10, lemma 9.10)

Deleting fewer than `3M` orbitals of a local region leaves its orbital graph connected, so
Proposition 9.4 gives the hypothesis of (9.3) for the order `k = ⌊5M/2⌋`. By Markov, outside a small event `ς(Y) ≤ e^{Mb}` and
all ratios of principal minors of order `k` are at most `e^{8Mb}`. On the count the sum of these minors is at least `e^{-kb₀}`,
so every one of them is large. A triple of sites with a small eigenvalue of order `⌈9M/4⌉` would carry a small minor.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal ComplexOrder

namespace QD.M5Triples

open QD.Lib.ImaginaryTools QD.Lib.VarsigmaCont QD.Lib.PosProducts QD.Lib.GaussMatrix

/-! ### Connectivity of a local region -/

/-- Two sites of `S` joined by a path of nearest-neighbour bonds inside `S`. -/
def Joined (S : Finset (Fin 3 → ℤ)) : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop :=
  Relation.ReflTransGen fun x y => x ∈ S ∧ y ∈ S ∧ IsNNBond x y

lemma Joined.symm {S : Finset (Fin 3 → ℤ)} {p q : Fin 3 → ℤ} (h : Joined S p q) : Joined S q p := by
  have hs : Std.Symm fun x y : Fin 3 → ℤ => x ∈ S ∧ y ∈ S ∧ IsNNBond x y := by
    refine ⟨fun x y h => ⟨h.2.1, h.1, ?_⟩⟩
    have h' := h.2.2
    unfold IsNNBond at h' ⊢
    rw [← h']
    exact Finset.sum_congr rfl fun i _ => by omega
  exact Relation.ReflTransGen.stdSymm.symm _ _ h

lemma isNNBond_update (p : Fin 3 → ℤ) (i : Fin 3) {d : ℤ} (hd : (p i - d).natAbs = 1) :
    IsNNBond p (Function.update p i d) := by
  unfold IsNNBond
  rw [Finset.sum_eq_single i]
  · rwa [Function.update_self]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- A straight segment inside `S` joins its ends. -/
lemma joined_segment {S : Finset (Fin 3 → ℤ)} (i : Fin 3) (c : ℤ) (p : Fin 3 → ℤ)
    (h : ∀ t ∈ Set.uIcc (p i) c, Function.update p i t ∈ S) : Joined S p (Function.update p i c) := by
  induction hn : (c - p i).natAbs generalizing p with
  | zero =>
    have : c = p i := by omega
    rw [this, Function.update_eq_self]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨d, hd1, hdn, hd⟩ : ∃ d, (p i - d).natAbs = 1 ∧ (c - d).natAbs = n ∧ d ∈ Set.uIcc (p i) c := by
      rcases le_total (p i) c with hle | hle
      · exact ⟨p i + 1, by omega, by omega, Set.mem_uIcc.2 (Or.inl ⟨by omega, by omega⟩)⟩
      · exact ⟨p i - 1, by omega, by omega, Set.mem_uIcc.2 (Or.inr ⟨by omega, by omega⟩)⟩
    have hp : p ∈ S := by simpa using h (p i) Set.left_mem_uIcc
    refine Relation.ReflTransGen.head ⟨hp, h d hd, isNNBond_update p i hd1⟩ ?_
    have := ih (Function.update p i d) (fun t ht => by
      rw [Function.update_idem]
      rw [Function.update_self] at ht
      exact h t (Set.uIcc_subset_uIcc hd Set.right_mem_uIcc ht)) (by rwa [Function.update_self])
    rwa [Function.update_idem] at this

lemma mem_cube_iff {a p : Fin 3 → ℤ} {k : ℕ} : p ∈ cube a k ↔ ∀ i, p i ∈ Finset.Icc (a i + 1) (a i + k) := by
  simp only [cube, box, Finset.mem_Icc, Pi.le_def, forall_and]

lemma card_cube_three (b : Fin 3 → ℤ) : (cube b 3).card = 27 := by
  have h : ∀ i, (Finset.Icc (b i + 1) (b i + (3 : ℕ))).card = 3 := fun i => by
    rw [Int.card_Icc]
    omega
  rw [cube, box, Pi.card_Icc]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A cube of side at least four with at most two sites removed is connected (proof of Lemma 9.10).
-/
lemma cube_joined {a : Fin 3 → ℤ} {k : ℕ} (hk : 4 ≤ k) {S F : Finset (Fin 3 → ℤ)} (hF : F.card ≤ 2)
    (hS : ∀ p ∈ cube a k, p ∉ F → p ∈ S) : ∃ h, ∀ p ∈ cube a k, p ∉ F → Joined S p h := by
  have hc : ∀ i, ∃ c ∈ Finset.Icc (a i + 1) (a i + k), ∀ f ∈ F, f i ≠ c := by
    intro i
    have hlt : (F.image fun f => f i).card < (Finset.Icc (a i + 1) (a i + k)).card := by
      refine lt_of_le_of_lt (Finset.card_image_le.trans hF) ?_
      rw [Int.card_Icc]
      omega
    obtain ⟨c, hc, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c, hc, fun f hf h => hcF (Finset.mem_image.2 ⟨f, hf, h⟩)⟩
  choose c hcI hcF using hc
  have move : ∀ p ∈ cube a k, ∀ i, (∀ t ∈ Set.uIcc (p i) (c i), Function.update p i t ∉ F) →
      Joined S p (Function.update p i (c i)) ∧ Function.update p i (c i) ∈ cube a k := by
    intro p hp i hfree
    have hin : ∀ t ∈ Set.uIcc (p i) (c i), Function.update p i t ∈ cube a k := by
      intro t ht
      rw [mem_cube_iff] at hp ⊢
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have h1 := Finset.mem_Icc.1 (hp j)
        have h2 := Finset.mem_Icc.1 (hcI j)
        rw [Set.mem_uIcc] at ht
        exact Finset.mem_Icc.2 (by omega)
      · rw [Function.update_of_ne hj]
        exact hp j
    exact ⟨joined_segment i (c i) p fun t ht => hS _ (hin t ht) (hfree t ht), hin _ Set.right_mem_uIcc⟩
  -- a point with an unmarked coordinate reaches the hub `c`
  have hub : ∀ p ∈ cube a k, ∀ i, (∀ f ∈ F, f i ≠ p i) → Joined S p c := by
    intro p hp i hi
    have two : ∀ i : Fin 3, ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by decide
    obtain ⟨j, l, hij, hil, hjl⟩ := two i
    have free : ∀ (q : Fin 3 → ℤ) (m n : Fin 3), m ≠ n → (∀ f ∈ F, f n ≠ q n) → ∀ t, Function.update q m t ∉ F := by
      intro q m n hmn hq t ht
      exact hq _ ht (by rw [Function.update_of_ne hmn.symm])
    obtain ⟨h1, m1⟩ := move p hp j fun t _ => free p j i hij.symm hi t
    set p1 := Function.update p j (c j) with hp1
    have hi1 : ∀ f ∈ F, f i ≠ p1 i := by
      rw [hp1, Function.update_of_ne hij]
      exact hi
    obtain ⟨h2, m2⟩ := move p1 m1 l fun t _ => free p1 l i hil.symm hi1 t
    set p2 := Function.update p1 l (c l) with hp2
    have hj2 : ∀ f ∈ F, f j ≠ p2 j := by
      rw [hp2, Function.update_of_ne hjl, hp1, Function.update_self]
      exact hcF j
    obtain ⟨h3, -⟩ := move p2 m2 i fun t _ => free p2 i j hij hj2 t
    have hend : Function.update p2 i (c i) = c := by
      funext m
      have three : ∀ i j l m : Fin 3, i ≠ j → i ≠ l → j ≠ l → m = i ∨ m = j ∨ m = l := by decide
      rcases three i j l m hij hil hjl with rfl | rfl | rfl
      · rw [Function.update_self]
      · rw [Function.update_of_ne hij.symm, hp2, Function.update_of_ne hjl, hp1, Function.update_self]
      · rw [Function.update_of_ne hil.symm, hp2, Function.update_self]
    rw [hend] at h3
    exact h1.trans (h2.trans h3)
  refine ⟨c, fun p hp hpF => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ t, Function.update p i t ∉ F := by
    by_contra hcon
    push Not at hcon
    choose t ht using hcon
    have hinj : Function.Injective fun i => Function.update p i (t i) := by
      intro i j hij
      by_contra hne
      have hfi : Function.update p i (t i) = p := by
        funext m
        by_cases hm : m = i
        · subst hm
          have := congrFun hij m
          simp only at this
          rw [this, Function.update_of_ne hne]
        · rw [Function.update_of_ne hm]
      exact hpF (hfi ▸ ht i)
    have h3 := Finset.card_le_card_of_injOn (fun i => Function.update p i (t i)) (s := Finset.univ) (t := F)
      (fun i _ => ht i) hinj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  obtain ⟨h1, m1⟩ := move p hp i fun t _ => hi t
  refine h1.trans (hub _ m1 i ?_)
  rw [Function.update_self]
  exact hcF i

/-- A local region with at most two sites removed is connected. -/
lemma region_joined {Λ Ω F : Finset (Fin 3 → ℤ)} {x : Fin 3 → ℤ} (hΩ : M5.IsLocalRegion Λ x Ω) (hF : F.card ≤ 2) :
    ∀ p ∈ Ω \ F, ∀ q ∈ Ω \ F, Joined (Ω \ F) p q := by
  obtain ⟨-, -, -, m, a, k, hk, hU, hchain⟩ := hΩ
  have hsub : ∀ i, cube (a i) (k i) ⊆ Ω := fun i p hp => by
    rw [hU, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, hp⟩
  have hcube : ∀ i, ∃ h, ∀ p ∈ cube (a i) (k i), p ∉ F → Joined (Ω \ F) p h := fun i =>
    cube_joined (hk i).1 hF fun p hp hpF => Finset.mem_sdiff.2 ⟨hsub i hp, hpF⟩
  choose h hh using hcube
  have hstep : ∀ i : Fin (m + 1), Joined (Ω \ F) (h i) (h 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      obtain ⟨b, hb⟩ := hchain i
      have hlt : F.card < (cube b 3).card := by
        rw [card_cube_three]
        omega
      obtain ⟨w, hw, hwF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hw' := Finset.mem_inter.1 (hb hw)
      exact ((hh _ w hw'.2 hwF).symm.trans (hh _ w hw'.1 hwF)).trans ih
  have h0 : ∀ p ∈ Ω \ F, Joined (Ω \ F) p (h 0) := by
    intro p hp
    obtain ⟨hpΩ, hpF⟩ := Finset.mem_sdiff.1 hp
    rw [hU, Finset.mem_biUnion] at hpΩ
    obtain ⟨i, -, hi⟩ := hpΩ
    exact (hh i p hi hpF).trans (hstep i)
  exact fun p hp q hq => (h0 p hp).trans (h0 q hq).symm

/-- Fewer than `3M` deleted orbitals leave the orbital graph of a local region connected (proof of Lemma
9.10). -/
lemma orbital_walk {Λ Ω : Finset (Fin 3 → ℤ)} {x : Fin 3 → ℤ} (hΩ : M5.IsLocalRegion Λ x Ω) {M : ℕ}
    (D : Finset (orbitalsOf M (Ω.subtype (· ∈ Λ)))) (hD : D.card < 3 * M)
    (u v : orbitalsOf M (Ω.subtype (· ∈ Λ))) (hu : u ∉ D) (hv : v ∉ D) :
    ∃ w : (orbitalGraph (nnGraph Λ) (Ω.subtype (· ∈ Λ)) M).Walk u v, ∀ y ∈ w.support, y ∉ D := by
  classical
  have hΩΛ : Ω ⊆ Λ := hΩ.2.1
  set F := Ω.filter fun s => ∀ y : orbitalsOf M (Ω.subtype (· ∈ Λ)), y.1.1.1 = s → y ∈ D with hFdef
  have hmem : ∀ (s : Fin 3 → ℤ) (hs : s ∈ Ω) (o : Fin M),
      ((⟨s, hΩΛ hs⟩ : Λ), o) ∈ orbitalsOf M (Ω.subtype (· ∈ Λ)) := fun s hs o => by
    simp [orbitalsOf, hs]
  have hF : F.card ≤ 2 := by
    have h : (F.attach ×ˢ (Finset.univ : Finset (Fin M))).card ≤ D.card := by
      refine Finset.card_le_card_of_injOn (fun p => ⟨_, hmem p.1.1 (Finset.mem_filter.1 p.1.2).1 p.2⟩) ?_ ?_
      · intro p _
        exact (Finset.mem_filter.1 p.1.2).2 _ rfl
      · intro p _ q _ h
        have h' := congrArg Subtype.val h
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h'
        exact Prod.ext (Subtype.ext h'.1) h'.2
    rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_fin] at h
    by_contra hcon
    have : 3 * M ≤ F.card * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hsite : ∀ y : orbitalsOf M (Ω.subtype (· ∈ Λ)), y.1.1.1 ∈ Ω := fun y => by
    have := y.2
    simpa [orbitalsOf] using this
  have hsurv : ∀ y : orbitalsOf M (Ω.subtype (· ∈ Λ)), y ∉ D → y.1.1.1 ∈ Ω \ F := fun y hy =>
    Finset.mem_sdiff.2 ⟨hsite y, fun h => hy ((Finset.mem_filter.1 h).2 y rfl)⟩
  have key : ∀ s, Joined (Ω \ F) s v.1.1.1 → ∀ y : orbitalsOf M (Ω.subtype (· ∈ Λ)), y.1.1.1 = s → y ∉ D →
      ∃ w : (orbitalGraph (nnGraph Λ) (Ω.subtype (· ∈ Λ)) M).Walk y v, ∀ z ∈ w.support, z ∉ D := by
    intro s hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro y hy hyD
      by_cases h : y = v
      · subst h
        exact ⟨.nil, by simpa using hyD⟩
      · have hadj : (orbitalGraph (nnGraph Λ) (Ω.subtype (· ∈ Λ)) M).Adj y v :=
          (SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl (Or.inl (Subtype.ext hy))⟩
        refine ⟨.cons hadj .nil, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hyD, hv]
    | @head s s' hstep _ ih =>
      intro y hy hyD
      obtain ⟨-, hs', hbond⟩ := hstep
      obtain ⟨hs'Ω, hs'F⟩ := Finset.mem_sdiff.1 hs'
      obtain ⟨y', hy's, hy'D⟩ : ∃ y' : orbitalsOf M (Ω.subtype (· ∈ Λ)), y'.1.1.1 = s' ∧ y' ∉ D := by
        by_contra hcon
        push Not at hcon
        exact hs'F (Finset.mem_filter.2 ⟨hs'Ω, hcon⟩)
      obtain ⟨w, hw⟩ := ih y' hy's hy'D
      have hne : y.1.1 ≠ y'.1.1 := by
        intro h
        have h' : s = s' := by rw [← hy, ← hy's, h]
        rw [h'] at hbond
        unfold IsNNBond at hbond
        simp at hbond
      have hadj : (orbitalGraph (nnGraph Λ) (Ω.subtype (· ∈ Λ)) M).Adj y y' := by
        refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (by rw [h]), Or.inl (Or.inr ?_)⟩
        refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩
        rw [hy, hy's]
        exact hbond
      refine ⟨.cons hadj w, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      exacts [hyD, hw z hz]
  exact key _ (region_joined hΩ hF _ (hsurv u hu) _ (hsurv v hv)) u rfl hu

/-- The nearest-neighbour graph of a set of sites of `ℤ³` has degree at most six. -/
lemma degree_nnGraph_le (Λ : Finset (Fin 3 → ℤ)) [DecidableRel (nnGraph Λ).Adj] (x : Λ) : (nnGraph Λ).degree x ≤ 6 := by
  classical
  set T : Finset (Fin 3 → ℤ) := (Finset.univ : Finset (Fin 3 × Bool)).image
    fun p => Function.update x.1 p.1 (x.1 p.1 + if p.2 then 1 else -1) with hT
  have hcard : T.card ≤ 6 := Finset.card_image_le.trans (by simp)
  refine le_trans ?_ hcard
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
  have h : IsNNBond x.1 y.1 := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hy).2 with h | h
    · exact h
    · unfold IsNNBond at h ⊢
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => by omega
  unfold IsNNBond at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)
  have h1 : (x.1 i - y.1 i).natAbs = 1 := by omega
  have h0 : ∀ j, j ≠ i → y.1 j = x.1 j := by
    intro j hj
    have h2 := Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    omega
  rw [Finset.mem_coe, hT, Finset.mem_image]
  have hy' : ∀ d : ℤ, y.1 i = d → Function.update x.1 i d = y.1 := by
    intro d hd
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hd]
    · rw [Function.update_of_ne hj, h0 j hj]
  rcases Int.natAbs_eq_iff.1 h1 with h2 | h2
  · exact ⟨(i, false), Finset.mem_univ _, hy' _ (by simp; omega)⟩
  · exact ⟨(i, true), Finset.mem_univ _, hy' _ (by simp; omega)⟩

/-! ### Eigenvalues, determinants and principal minors -/

section Linear

variable {n : Type*} [Fintype n] [DecidableEq n] {A W : Matrix n n ℂ}

lemma eigDesc_eq_eigenvalues₀ (hA : A.IsHermitian) (x : Fin (Fintype.card n)) :
    eigDesc A (x.1 + 1) = hA.eigenvalues₀ x := by
  rw [eigDesc, dite_eq_left ⟨hA, Nat.le_add_left 1 x.1, x.2⟩]
  rfl

lemma det_eq_prod_eigDesc (hA : A.IsHermitian) :
    A.det = ((∏ j ∈ Finset.range (Fintype.card n), eigDesc A (j + 1) : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues, ← Fin.prod_univ_eq_prod_range, Complex.ofReal_prod]
  refine (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _ fun x => ?_).symm
  rw [eigDesc_eq_eigenvalues₀ hA, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rfl

/-- The elementary symmetric polynomial of order `k` in the eigenvalues is the sum of the principal minors of order `k`, and is at
least the product of the `k` largest eigenvalues (proof of Lemma 9.10). -/
lemma prod_eigDesc_le_sum_minors (hW : W.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∏ j ∈ Finset.range k, eigDesc W (j + 1) ≤ ∑ J ∈ Finset.univ.powersetCard k, (principalMinor W J).re := by
  have hH := hW.1
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hsum : ∑ J ∈ Finset.univ.powersetCard k, principalMinor W J =
      ((∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, hH.eigenvalues i : ℝ) : ℂ) := by
    have h1 := Matrix.charpoly_coeff_eq_sum_minors W k hk
    have hcard : Multiset.card (Finset.univ.val.map fun i => ((hH.eigenvalues i : ℝ) : ℂ)) = Fintype.card n := by
      rw [Multiset.card_map]
      rfl
    have h2 : W.charpoly.coeff (Fintype.card n - k) = (-1) ^ k *
        (Finset.univ.val.map fun i => ((hH.eigenvalues i : ℝ) : ℂ)).esymm k := by
      have h3 : W.charpoly = ((Finset.univ.val.map fun i => ((hH.eigenvalues i : ℝ) : ℂ)).map
          fun t => Polynomial.X - Polynomial.C t).prod := by
        rw [hH.charpoly_eq, Multiset.map_map]
        rfl
      rw [h3, Multiset.prod_X_sub_C_coeff _ (by omega), hcard, Nat.sub_sub_self hk]
    rw [h2] at h1
    have h4 := mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.2 (one_ne_zero' ℂ))) h1
    rw [Finset.esymm_map_val] at h4
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_prod]
    exact h4.symm
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  rw [hre]
  set f : Fin k → n := fun j => e (Fin.castLE hk j) with hf
  have hfi : Function.Injective f := e.injective.comp (Fin.castLE_injective hk)
  have htop : ∏ i ∈ Finset.univ.map ⟨f, hfi⟩, hH.eigenvalues i = ∏ j ∈ Finset.range k, eigDesc W (j + 1) := by
    rw [Finset.prod_map, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    change hH.eigenvalues (e (Fin.castLE hk j)) = eigDesc W ((Fin.castLE hk j).1 + 1)
    rw [eigDesc_eq_eigenvalues₀ hH, Matrix.IsHermitian.eigenvalues]
    exact congrArg _ (e.symm_apply_apply _)
  rw [← htop]
  refine Finset.single_le_sum (f := fun s => ∏ i ∈ s, hH.eigenvalues i)
    (fun s _ => Finset.prod_nonneg fun i _ => hW.eigenvalues_nonneg i) ?_
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

/-- For a decreasing sequence the factors above one come first. -/
lemma prod_max_one_eq (f : ℕ → ℝ) (n : ℕ) (hf : ∀ i j, i ≤ j → j < n → f j ≤ f i) :
    ∃ m ≤ n, ∏ j ∈ Finset.range n, max 1 (f j) = ∏ j ∈ Finset.range m, f j := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    by_cases h : 1 ≤ f n
    · refine ⟨n + 1, le_rfl, Finset.prod_congr rfl fun j hj => max_eq_right ?_⟩
      have := Finset.mem_range.1 hj
      exact h.trans (hf j n (by omega) (by omega))
    · obtain ⟨m, hm, e⟩ := ih fun i j hij hj => hf i j hij (by omega)
      refine ⟨m, by omega, ?_⟩
      rw [Finset.prod_range_succ, max_eq_left (le_of_not_ge h), mul_one, e]

end Linear

/-- The deterministic step (proof of Lemma 9.10): a large sum of principal minors of order `k` with bounded ratios forces each of
them to
be large, while a small eigenvalue of order `r` of a larger compression makes one of them small. -/
lemma no_small_eigenvalue (hI : QD.CauchyInterlacing.Stmt) {n β : Type} [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] {W : Matrix n n ℂ} (hW : W.PosSemidef) (J : Finset n)
    {B : Matrix β β ℂ} (hB : B.PosSemidef) (U : Matrix β J ℂ) (hU : Uᴴ * U = 1) (hUB : Uᴴ * B * U = compress W J)
    {k r N : ℕ} (hJ : J.card = k) (hr : 1 ≤ r) (hrk : r ≤ k) (hkβ : k ≤ Fintype.card β) (hkn : k ≤ Fintype.card n)
    {b b₀ : ℝ} (hb : 1 ≤ b) (hN : 20 ≤ N)
    (hkb : (k : ℝ) * b₀ ≤ 5 / 2 * N * b)
    (hratio : ∀ J' : Finset n, J'.card = k → (principalMinor W J').re ≤ Real.exp (8 * N * b) * (principalMinor W J).re)
    (hcount : ∀ j, 1 ≤ j → j ≤ k → Real.exp (-b₀) ≤ eigDesc W j)
    (hsmall : eigDesc B r < Real.exp (-(100 * b))) (hς : varsigma W ≤ Real.exp (N * b))
    (hn : (2 : ℝ) ^ Fintype.card n ≤ Real.exp (N * b))
    (hNk : (N : ℝ) * 20 ≤ 100 * ((k - r + 1 : ℕ) : ℝ)) : False := by
  have hcardJ : Fintype.card J = k := by rw [Fintype.card_coe, hJ]
  set P := compress W J with hP
  have hPp : P.PosSemidef := hW.submatrix _
  -- the lower bound for the minor on `J`
  have hlow : Real.exp (-b₀) ^ k ≤
      Real.exp (N * b) * (Real.exp (8 * N * b) * (principalMinor W J).re) := by
    have h1 : Real.exp (-b₀) ^ k ≤ ∏ j ∈ Finset.range k, eigDesc W (j + 1) := by
      conv_lhs => rw [← Finset.card_range k, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj => ?_
      have := Finset.mem_range.1 hj
      exact hcount _ (by omega) (by omega)
    have h2 := Finset.sum_le_card_nsmul (Finset.univ.powersetCard k) (fun J' => (principalMinor W J').re) _
      fun J' hJ' => hratio J' (Finset.mem_powersetCard.1 hJ').2
    have h3 : 0 ≤ Real.exp (8 * N * b) * (principalMinor W J).re := by
      have h := hratio J hJ
      have h0 : 0 ≤ (principalMinor W J).re := (Complex.nonneg_iff.1 hPp.det_nonneg).1
      positivity
    have h4 : (((Finset.univ : Finset n).powersetCard k).card : ℝ) ≤ Real.exp (N * b) := by
      refine le_trans ?_ hn
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact_mod_cast Nat.choose_le_two_pow _ _
    rw [nsmul_eq_mul] at h2
    exact h1.trans ((prod_eigDesc_le_sum_minors hW hkn).trans (h2.trans (mul_le_mul_of_nonneg_right h4 h3)))
  -- the upper bound
  have hup : (principalMinor W J).re ≤ Real.exp (N * b) * Real.exp (-(100 * b)) ^ (k - r + 1) := by
    have hdet : (principalMinor W J).re = ∏ j ∈ Finset.range k, eigDesc P (j + 1) := by
      have h := det_eq_prod_eigDesc hPp.1
      rw [hcardJ] at h
      change P.det.re = _
      rw [h, Complex.ofReal_re]
    have hsplit : r - 1 ≤ k := by omega
    rw [hdet, ← Finset.prod_range_mul_prod_Ico _ hsplit]
    have hP0 : ∀ j < k, 0 ≤ eigDesc P (j + 1) := fun j hj =>
      (eigDesc_nonneg_antitone hPp (i := j + 1) (by omega) le_rfl (by omega)).1
    have hfirst : ∏ j ∈ Finset.range (r - 1), eigDesc P (j + 1) ≤ Real.exp (N * b) := by
      have h1 : ∏ j ∈ Finset.range (r - 1), eigDesc P (j + 1) ≤
          ∏ j ∈ Finset.range (r - 1), max 1 (eigDesc W (j + 1)) := by
        refine Finset.prod_le_prod₀ (fun j hj => hP0 j (by have := Finset.mem_range.1 hj; omega)) fun j hj => ?_
        have := Finset.mem_range.1 hj
        exact (((hI n Unit W hW.1).2 J (j + 1) (by omega) (by omega)).2).trans (le_max_right _ _)
      obtain ⟨m, hm, e⟩ := prod_max_one_eq (fun j => eigDesc W (j + 1)) (r - 1) fun i j hij hj =>
        (eigDesc_nonneg_antitone hW (i := i + 1) (by omega) (by omega) (by omega)).2
      have h2 : ∏ j ∈ Finset.range m, eigDesc W (j + 1) = ∏ j ∈ Finset.Icc 1 m, eigDesc W j := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
        exact Finset.prod_congr rfl fun j _ => by rw [add_comm]
      exact h1.trans (e.le.trans (h2.le.trans ((prod_eigDesc_le_varsigma hW (by omega)).trans hς)))
    have hlast : ∏ j ∈ Finset.Ico (r - 1) k, eigDesc P (j + 1) ≤ Real.exp (-(100 * b)) ^ (k - r + 1) := by
      have hc : k - r + 1 = (Finset.Ico (r - 1) k).card := by
        rw [Nat.card_Ico]
        omega
      rw [hc, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun j hj => hP0 j (Finset.mem_Ico.1 hj).2) fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      have h1 := ((hI β J B hB.1).1 U hU (j + 1) (by omega) (by omega)).2
      rw [hUB] at h1
      exact h1.trans (((eigDesc_nonneg_antitone hB hr (by omega) (by omega)).2).trans hsmall.le)
    exact mul_le_mul hfirst hlast
      (Finset.prod_nonneg fun j hj => hP0 j (Finset.mem_Ico.1 hj).2) (Real.exp_pos _).le
  have h := hlow.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)
    (Real.exp_pos _).le)
  simp only [← Real.exp_nat_mul, ← Real.exp_add] at h
  rw [Real.exp_le_exp] at h
  have h1 := mul_le_mul_of_nonneg_right hNk (zero_le_one.trans hb)
  have h2 : (0 : ℝ) < N * b := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  nlinarith

/-! ### The estimate -/

theorem proof : QD.M5Minors.Stmt → QD.Paths.Stmt → QD.Products.Stmt → QD.M5PositiveClaim.Stmt →
    QD.CauchyInterlacing.Stmt → QD.M5Triples.Stmt := by
  intro hMin hPaths _ hPos hI cg Cg Cz hcg hC
  classical
  obtain ⟨C₁, hC₁, M₀, hmin⟩ := hMin cg Cg Cz hcg hC 6
  refine ⟨C₁ + 3, by linarith, max M₀ 20, ?_⟩
  intro M hM n Λ _ μ hμ z hz hzC x Ω hΩ b₀ b hb₀ hbb hΩb
  have hM20 : 20 ≤ M := (le_max_right _ _).trans hM
  have hb : 1 ≤ b := hb₀.trans hbb
  have hΩΛ : Ω ⊆ Λ := hΩ.2.1
  set Ω' : Finset Λ := Ω.subtype (· ∈ Λ) with hΩ'
  have hΩ'c : Ω'.card = Ω.card := by
    rw [hΩ', Finset.card_subtype, Finset.filter_true_of_mem fun y hy => hΩΛ hy]
  set I₀ := orbitalsOf M Ω' with hI₀
  have hcard : Fintype.card I₀ = M * Ω.card := by
    rw [Fintype.card_coe, hI₀, orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin, hΩ'c, mul_comm]
  have hΩ3 : 3 ≤ Ω.card := by
    obtain ⟨-, -, -, m, a, s, hs, hU, -⟩ := hΩ
    have h1 : cube (a 0) 3 ⊆ Ω := by
      intro y hy
      rw [hU, Finset.mem_biUnion]
      refine ⟨0, Finset.mem_univ _, mem_cube_iff.2 fun i => ?_⟩
      have h := Finset.mem_Icc.1 (mem_cube_iff.1 hy i)
      have := (hs 0).1
      exact Finset.mem_Icc.2 (by omega)
    have h2 := Finset.card_le_card h1
    rw [card_cube_three] at h2
    omega
  set k := 5 * M / 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 * M := by omega
  have hkΩ : k ≤ M * Ω.card := hk3.trans (by rw [mul_comm 3]; exact Nat.mul_le_mul_left M hΩ3)
  set r := ⌈(9 / 4 : ℝ) * M⌉₊ with hr
  have hr4 : 4 * r ≤ 9 * M + 3 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 / 4 * M by positivity)
    rw [← hr] at h
    have h' : ((4 * r : ℕ) : ℝ) < ((9 * M + 4 : ℕ) : ℝ) := by
      push_cast
      linarith
    have := Nat.cast_lt.1 h'
    omega
  have hr1 : 1 ≤ r := by
    rw [hr, Nat.one_le_ceil_iff]
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  have hpaths : ∀ I J : Finset I₀, I.card = k → J.card = k → HasDisjointPaths (orbitalGraph (nnGraph Λ) Ω' M) I J := by
    intro I J hIc hJc
    have h := hPaths I₀ (orbitalGraph (nnGraph Λ) Ω' M) I J (by omega) fun D hD => by
      obtain ⟨u, hu, huD⟩ := Finset.exists_mem_notMem_of_card_lt_card hD
      obtain ⟨v, hv, hvD⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < J.card by omega)
      exact ⟨u, hu, huD, v, hv, hvD, orbital_walk hΩ D (by omega) u v huD hvD⟩
    obtain ⟨t, p, hp, -⟩ := h
    exact ⟨t, p, hp⟩
  obtain ⟨hmom, hrat⟩ := hmin M ((le_max_left _ _).trans hM) Λ (nnGraph Λ) (degree_nnGraph_le Λ) μ hμ z hz hzC Ω'
  have hrat' := hrat k hk1 (by rw [hΩ'c]; exact hkΩ) hpaths
  set E : ℝ := Real.exp (C₁ * (M * Ω.card)) with hE
  have hmomE : (M : ℝ) * Ω'.card = M * Ω.card := by rw [hΩ'c]
  rw [hmomE] at hmom hrat'
  set T : ℝ := Real.exp (M * b / 8) with hT
  have hT0 : 0 < T := Real.exp_pos _
  -- measurability
  set Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix I₀ I₀ ℂ := fun H => compressedResolvent H z I₀ with hY
  have hYm : ∀ i j, Measurable fun H => Y H i j := by
    intro i j
    have hA : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      by
        refine Measurable.of_eval fun a => Measurable.of_eval fun c => ?_
        change Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => H a c - (z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) a c
        have h : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => H a c :=
          (measurable_pi_apply c).comp (measurable_pi_apply a)
        exact h.sub_const _
    exact (measurable_pi_apply j.1).comp ((measurable_pi_apply i.1).comp (QD.Lib.ItoTools.measurable_matinv hA))
  set f₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ≥0∞ := fun H => ENNReal.ofReal (varsigma (Y H) ^ (1 / 8 : ℝ)) with hf₁
  have hf₁m : Measurable f₁ := by
    have h : Measurable fun H => fun i j => Y H i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hYm i j
    have h2 : Measurable fun Z : I₀ → I₀ → ℂ => varsigma (Matrix.of Z) :=
      (continuous_vs.comp (continuous_id : Continuous fun Z : I₀ → I₀ → ℂ => Z)).measurable
    exact ((h2.comp h).pow_const _).ennreal_ofReal
  set d : Finset I₀ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ :=
    fun J H => (principalMinor (matImPart (Y H)) J).re with hd
  have hdm : ∀ J, Measurable (d J) := by
    intro J
    refine Complex.measurable_re.comp (QD.Lib.ItoTools.measurable_matdet fun i j => ?_)
    change Measurable fun H => (2 * Complex.I)⁻¹ * (Y H i.1 j.1 - star (Y H j.1 i.1))
    exact ((hYm _ _).sub (continuous_star.measurable.comp (hYm _ _))).const_mul _
  set f₂ : Finset I₀ × Finset I₀ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ≥0∞ :=
    fun p H => (ENNReal.ofReal (d p.2 H) / ENNReal.ofReal (d p.1 H)) ^ (1 / 64 : ℝ) with hf₂
  have hf₂m : ∀ p, Measurable (f₂ p) := fun p =>
    ((hdm p.2).ennreal_ofReal.div (hdm p.1).ennreal_ofReal).pow_const _
  set P := (Finset.univ : Finset I₀).powersetCard k with hPdef
  -- the exceptional sets
  set E₁ := {H | ENNReal.ofReal T ≤ f₁ H} with hE₁
  set E₂ := ⋃ p ∈ P ×ˢ P, {H | ENNReal.ofReal T ≤ f₂ p H} with hE₂
  set Z := {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ¬ (H.IsHermitian ∧ ∀ J ∈ P, 0 < d J H)} with hZ
  have hZ0 : μ Z = 0 := by
    have h1 : ∀ᵐ H ∂μ, H.IsHermitian := by
      obtain ⟨v, hv, -, -, -, rfl⟩ := hμ
      have hsym : ∀ a c : Λ × Fin M, √(v a.1 c.1) = √(v c.1 a.1) := fun a c => by rw [hv]
      have hm : Measurable (gaussMatOfNoise fun a c : Λ × Fin M => √(v a.1 c.1)) :=
        (continuous_gauss _).measurable
      have hs : MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | H.IsHermitian} := by
        have : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | H.IsHermitian} = ⋂ a, ⋂ c, {H | star (H c a) = H a c} := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun h a c => h.apply a c, fun h => Matrix.IsHermitian.ext h⟩
        rw [this]
        refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun c => measurableSet_eq_fun ?_ ?_
        · exact continuous_star.measurable.comp ((measurable_pi_apply a).comp (measurable_pi_apply c))
        · exact (measurable_pi_apply c).comp (measurable_pi_apply a)
      exact (ae_map_iff hm.aemeasurable hs).2 (ae_of_all _ fun g => gauss_isHermitian hsym g)
    have h2 : ∀ᵐ H ∂μ, ∀ J ∈ P, 0 < d J H := by
      refine (ae_ball_iff P.countable_toSet).2 fun J hJ => ?_
      have hJc := (Finset.mem_powersetCard.1 hJ).2
      exact (hrat' J J hJc hJc).1
    exact ae_iff.1 (h1.and h2)
  have markov : ∀ (f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ≥0∞), Measurable f → ∀ c : ℝ,
      ∫⁻ H, f H ∂μ ≤ ENNReal.ofReal c → μ {H | ENNReal.ofReal T ≤ f H} ≤ ENNReal.ofReal (c / T) := by
    intro f hf c hfc
    rw [ENNReal.ofReal_div_of_pos hT0]
    exact (meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 hT0).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hfc _)
  have hμ₁ : μ E₁ ≤ ENNReal.ofReal (2 * E / T) := by
    refine markov f₁ hf₁m _ ((lintegral_mono fun H => ENNReal.ofReal_le_ofReal ?_).trans hmom)
    exact le_add_of_nonneg_right (Real.rpow_nonneg
      (zero_le_one.trans (one_le_vs (compressionInverse H z I₀))) _)
  have hμ₂ : μ E₂ ≤ ENNReal.ofReal ((4 : ℝ) ^ (M * Ω.card) * (E / T)) := by
    have hPc : P.card ≤ 2 ^ (M * Ω.card) := by
      rw [hPdef, Finset.card_powersetCard, Finset.card_univ, hcard]
      exact Nat.choose_le_two_pow _ _
    have hPP : (((P ×ˢ P).card : ℕ) : ℝ) ≤ (4 : ℝ) ^ (M * Ω.card) := by
      have h : (P ×ˢ P).card ≤ 4 ^ (M * Ω.card) := by
        rw [Finset.card_product, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
        exact Nat.mul_le_mul hPc hPc
      exact_mod_cast h
    have h1 : ∀ p ∈ P ×ˢ P, μ {H | ENNReal.ofReal T ≤ f₂ p H} ≤ ENNReal.ofReal (E / T) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      exact markov _ (hf₂m p) _ (hrat' p.1 p.2 (Finset.mem_powersetCard.1 hp1).2 (Finset.mem_powersetCard.1 hp2).2).2
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPP (div_nonneg (Real.exp_pos _).le hT0.le))
  -- the inclusion
  refine (measure_mono (t := E₁ ∪ E₂ ∪ Z) ?_).trans ?_
  · rintro H ⟨hcnt, A, hA, hA3, hsmall⟩
    by_contra hcon
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    obtain ⟨hH, hdpos⟩ : H.IsHermitian ∧ ∀ J ∈ P, 0 < d J H := not_not.1 h3
    set W := compress (matImPart (matResolvent H z)) I₀ with hW
    have hIm : (matImPart (matResolvent H z)).PosSemidef := by
      have h : matImPart (matResolvent H z) = (z.im : ℂ) • ((matResolvent H z)ᴴ * matResolvent H z) :=
        (matImPart_resolvent hH hz).1
      rw [h]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.2 hz.le)
    have hWp : W.PosSemidef := hIm.submatrix _
    have hWY : matImPart (Y H) = W := rfl
    -- `ς(W) ≤ ς(Y) ≤ e^{Mb}`
    have hvs : varsigma (Y H) ≤ Real.exp (M * b) := by
      by_contra hlt
      push Not at hlt
      refine h1 (ENNReal.ofReal_le_ofReal ?_)
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hlt.le (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rwa [← Real.exp_mul, show (M : ℝ) * b * (1 / 8) = M * b / 8 by ring] at h
    have hvsW : varsigma W ≤ Real.exp (M * b) := hWY ▸ ((hPos (Λ × Fin M) H hH z hz I₀).1).trans hvs
    -- the ratios
    have hratio : ∀ J J' : Finset I₀, J.card = k → J'.card = k →
        (principalMinor W J').re ≤ Real.exp (8 * M * b) * (principalMinor W J).re := by
      intro J J' hJ hJ'
      have hJP : J ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ⟩
      have hJ'P : J' ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ'⟩
      have hpos : 0 < d J H := hdpos J hJP
      change d J' H ≤ Real.exp (8 * M * b) * d J H
      by_contra hlt
      push Not at hlt
      refine h2 (Set.mem_biUnion (x := (J, J')) (Finset.mem_product.2 ⟨hJP, hJ'P⟩) ?_)
      change ENNReal.ofReal T ≤ (ENNReal.ofReal (d J' H) / ENNReal.ofReal (d J H)) ^ (1 / 64 : ℝ)
      have hq : Real.exp (8 * M * b) ≤ d J' H / d J H := (le_div_iff₀ hpos).2 hlt.le
      rw [← ENNReal.ofReal_div_of_pos hpos,
        ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le (Real.exp_pos _) hq)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hq (show (0 : ℝ) ≤ 1 / 64 by norm_num)
      rwa [← Real.exp_mul, show 8 * (M : ℝ) * b * (1 / 64) = M * b / 8 by ring] at h
    -- the minor among the orbitals of the triple
    have hA3M : (orbitalsOf M A).card = 3 * M := by
      rw [orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin, hA3]
    have hAI : orbitalsOf M A ⊆ I₀ := Finset.product_subset_product_left hA
    obtain ⟨J₀, hJ₀, hJ₀c⟩ := Finset.exists_subset_card_eq (show k ≤ (orbitalsOf M A).card by omega)
    set J : Finset I₀ := J₀.subtype (· ∈ I₀) with hJdef
    have hJc : J.card = k := by
      rw [hJdef, Finset.card_subtype, Finset.filter_true_of_mem fun y hy => hAI (hJ₀ hy), hJ₀c]
    have hJA : ∀ q : J, q.1.1 ∈ orbitalsOf M A := fun q => hJ₀ (Finset.mem_subtype.1 q.2)
    set B := compress (matImPart (matResolvent H z)) (orbitalsOf M A) with hB
    have hBp : B.PosSemidef := hIm.submatrix _
    set U : Matrix (orbitalsOf M A) J ℂ :=
      (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).submatrix Subtype.val (fun q : J => q.1.1) with hUdef
    set V : Matrix (orbitalsOf M A) J ℂ := Matrix.of fun a q => if a = ⟨q.1.1, hJA q⟩ then 1 else 0 with hV
    have hUV : U = V := by
      refine Matrix.ext fun a q => ?_
      simp only [hUdef, hV, Matrix.submatrix_apply, Matrix.one_apply, Matrix.of_apply, Subtype.ext_iff]
    have hmul : ∀ (X : Matrix (orbitalsOf M A) J ℂ) (p q : J), (Vᴴ * X) p q = X ⟨p.1.1, hJA p⟩ q := by
      intro X p q
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨p.1.1, hJA p⟩]
      · simp [hV]
      · intro a _ ha
        simp [hV, ha]
      · simp
    have hUU : Uᴴ * U = 1 := by
      refine Matrix.ext fun p q => ?_
      rw [hUV, hmul, Matrix.one_apply]
      have : (p.1.1 = q.1.1) = (p = q) := propext
        ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
      simp only [hV, Matrix.of_apply, Subtype.mk.injEq, this]
    have hUB : Uᴴ * B * U = compress W J := by
      refine Matrix.ext fun p q => ?_
      rw [hUV, Matrix.mul_assoc, hmul, Matrix.mul_apply, Finset.sum_eq_single ⟨q.1.1, hJA q⟩]
      · simp only [hV, Matrix.of_apply, ite_true, mul_one]
        rfl
      · intro a _ ha
        simp [hV, ha]
      · simp
    have hkn : k ≤ Fintype.card I₀ := hcard ▸ hkΩ
    have h3M : 3 * M ≤ Fintype.card I₀ := by
      rw [hcard, mul_comm 3]
      exact Nat.mul_le_mul_left M hΩ3
    refine no_small_eigenvalue hI (N := M) (b := b) (b₀ := b₀) hWp J hBp U hUU hUB (r := r) hJc hr1
      (by omega) (by rw [Fintype.card_coe]; omega) hkn hb hM20 ?_
      (fun J' hJ' => hratio J J' hJc hJ') ?_ hsmall hvsW ?_ ?_
    · have h1 : (k : ℝ) ≤ 5 / 2 * M := by
        have : ((2 * k : ℕ) : ℝ) ≤ ((5 * M : ℕ) : ℝ) := by exact_mod_cast (show 2 * k ≤ 5 * M by omega)
        push_cast at this
        linarith
      exact mul_le_mul h1 hbb (zero_le_one.trans hb₀) (by positivity)
    · intro j hj1 hj2
      have h := (eigDesc_nonneg_antitone hWp hj1 (show j ≤ 3 * M by omega) h3M).2
      exact le_trans hcnt h
    · rw [hcard]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      refine (pow_le_pow_left₀ zero_le_two h2 _).trans ?_
      rw [Real.exp_one_pow, Real.exp_le_exp, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hΩb (Nat.cast_nonneg _)
    · have h : M * 20 ≤ 100 * (k - r + 1) := by omega
      exact_mod_cast h
  -- the union bound
  have hfin : (2 + (4 : ℝ) ^ (M * Ω.card)) * (E / T) ≤
      Real.exp ((C₁ + 3) * (M * Ω.card) - M * b / 8) := by
    have hm : M * Ω.card ≠ 0 := by
      have := Nat.mul_le_mul_left M hΩ3
      omega
    have h1 : (2 : ℝ) + 4 ^ (M * Ω.card) ≤ Real.exp (3 * (M * Ω.card)) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h8 : (8 : ℝ) ^ (M * Ω.card) ≤ Real.exp (3 * (M * Ω.card)) := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8)
          (show (8 : ℝ) ≤ Real.exp 1 ^ 3 by
            have := pow_le_pow_left₀ zero_le_two h2 3
            norm_num at this ⊢
            exact this) (M * Ω.card)
        rwa [← pow_mul, Real.exp_one_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
      refine le_trans ?_ h8
      have h4 : (4 : ℝ) ≤ 4 ^ (M * Ω.card) := le_self_pow₀ (by norm_num) hm
      have h5 : (2 : ℝ) ≤ 2 ^ (M * Ω.card) := le_self_pow₀ (by norm_num) hm
      rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.exp_pos _).le hT0.le)).trans (le_of_eq ?_)
    rw [hT, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  calc μ (E₁ ∪ E₂ ∪ Z) ≤ μ E₁ + μ E₂ + μ Z := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (2 * E / T) + ENNReal.ofReal ((4 : ℝ) ^ (M * Ω.card) * (E / T)) + 0 :=
        add_le_add (add_le_add hμ₁ hμ₂) hZ0.le
    _ = ENNReal.ofReal ((2 + (4 : ℝ) ^ (M * Ω.card)) * (E / T)) := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end QD.M5Triples
