module

public import QD.Proofs.M11Interior.Boxes
public import QD.Proofs.M11Interior.Facts
public import QD.Lib.CubeOffsets
public import QD.Statements.M11.M11Reconstruction

/-!
# Lemma 16.7: the forms of `B^Λ` and `B_J` far inside the cube

A retained pair of boxes seen by the field is the same pair for the two forms, so their difference is the form of the difference
of the two blocks. The stationary form omits the other pairs, whose terms in the cube form have small blocks. Both parts are
summed over the offsets by (16.8) (`QD.M11Reconstruction.Stmt`).
-/

@[expose] public section

namespace QD.M11Interior

open QD.Lib.MeansSeen QD.Lib.ReconBoxes QD.Lib.CubeOffsets

variable {M : ℕ} {Λ : Finset Site} {J E δ CF : ℝ} {a t : Site} {n L : ℕ} {sol : UpperSolMap M} {cf : Cond}
  {w : LatticeDirection M → ℝ} {R : Site → Site → ℝ} {p p' : EdgeScalarField Site}

/-- The norm of a field on the cube, over its sites and internal bonds. -/
noncomputable def cN (Λ : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))

/-- The pair of box indices is seen from a site far inside the cube. -/
def Near (Λ : Finset Site) (J : ℝ) (t : Site) (L : ℕ) (m m' : Site) : Prop :=
  ∃ c, Btw m m' c ∧ ∃ x ∈ latticeBox t L c, FarIn Λ J x

/-- The values of a field on the sites and the internal bonds of `Λ`. -/
noncomputable def intl (Λ : Finset Site) (p : EdgeScalarField Site) : EdgeScalarField Site := by
  classical
  exact fun x c => if x ∈ Λ ∧ ∀ i, c = some i → x + coordVec i ∈ Λ then p x c else 0

lemma intl_apply (x : Site) (c : Option (Fin 3)) [Decidable (x ∈ Λ ∧ ∀ i, c = some i → x + coordVec i ∈ Λ)] :
    intl Λ p x c = if x ∈ Λ ∧ ∀ i, c = some i → x + coordVec i ∈ Λ then p x c else 0 := by
  unfold intl
  split_ifs <;> rfl

lemma agreeInt_add (q : EdgeScalarField Site) : AgreeInt Λ (p' + q) (intl Λ p' + q) := by
  classical
  intro x hx
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, intl_apply, ite_eq_left ⟨hx, fun i h => by cases h⟩]
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, intl_apply,
      ite_eq_left ⟨hx, fun j h => Option.some.inj h ▸ hi⟩]

lemma agreeInt_sub (q : EdgeScalarField Site) : AgreeInt Λ (p' - q) (intl Λ p' - q) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact agreeInt_add (-q)

lemma intl_off {x : Site} (hx : x ∉ Λ) (c : Option (Fin 3)) : intl Λ p x c = 0 := by
  classical
  rw [intl_apply, ite_eq_right fun h => hx h.1]

/-! ### The norms -/

lemma sum_intl_sq (x : Site) (hx : x ∈ Λ) : ∑ c, intl Λ p x c ^ 2 =
    p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0 := by
  classical
  rw [Fintype.sum_option, intl_apply, ite_eq_left ⟨hx, fun i h => by cases h⟩]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intl_apply]
  by_cases h : x + coordVec i ∈ Λ
  · rw [ite_eq_left ⟨hx, fun j e => Option.some.inj e ▸ h⟩, ite_eq_left h]
  · rw [ite_eq_right fun hh => h (hh.2 i rfl), ite_eq_right h, zero_pow two_ne_zero]

lemma support_intl_sq : (Function.support fun x => ∑ c, intl Λ p x c ^ 2) ⊆ Λ := by
  intro x hx
  by_contra h
  exact hx (Finset.sum_eq_zero fun c _ => by rw [intl_off h, zero_pow two_ne_zero])

lemma norm_intl : √(∑ᶠ x : Site, ∑ c, intl Λ p x c ^ 2) = cN Λ p := by
  rw [finsum_eq_sum_of_support_subset _ support_intl_sq]
  unfold cN
  rw [Finset.sum_congr rfl fun x hx => sum_intl_sq x hx]

lemma cN_intl : cN Λ (intl Λ p) = cN Λ p := by
  classical
  unfold cN
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  · rw [intl_apply, ite_eq_left ⟨hx, fun i h => by cases h⟩]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [intl_apply, ite_eq_left ⟨hx, fun j e => Option.some.inj e ▸ h⟩]
    · rfl

lemma cN_le (hp : ∀ x c, p x c ≠ 0 → x ∈ Λ) : cN Λ p ≤ √(∑ᶠ x : Site, ∑ c, p x c ^ 2) := by
  have hs : (Function.support fun x => ∑ c, p x c ^ 2) ⊆ Λ := by
    intro x hx
    by_contra h
    refine hx (Finset.sum_eq_zero fun c _ => ?_)
    have : p x c = 0 := by
      by_contra h0
      exact h (hp x c h0)
    rw [this, zero_pow two_ne_zero]
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold cN
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  rw [Fintype.sum_option]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-! ### The boxes seen from far inside -/

lemma latticeBox_nonempty (t : Site) (hL : 0 < L) (c : Site) : (latticeBox t L c).Nonempty := by
  unfold latticeBox box
  refine Finset.nonempty_Icc.2 fun i => ?_
  change t i + L * c i ≤ t i + L * c i + L - 1
  omega

lemma near_boxes (hJ : 1000 ≤ J) {m m' : Site} (hd : (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ))
    (h : Near (cube a n) J t ⌈J⌉₊ m m') : ∀ c, Btw m m' c →
      cubeBox a n t ⌈J⌉₊ c = latticeBox t ⌈J⌉₊ c ∧ latticeBox t ⌈J⌉₊ c ⊆ cube a n := by
  obtain ⟨c0, hc0, x0, hx0, hfar⟩ := h
  have hL : 0 < ⌈J⌉₊ := Nat.ceil_pos.2 (by linarith)
  intro c hc
  obtain ⟨x, hx⟩ := latticeBox_nonempty t hL c
  exact cubeBox_of_margin hL hx (margin_of_far hJ hfar hx0 hc0 hc hd hx)

/-- A field far inside which is unseen by the lattice boxes is unseen by the boxes of the cube. -/
lemma unseen_of_not_near (hJ : 1000 ≤ J) (hp : ∀ x c, p x c ≠ 0 → FarIn (cube a n) J x) {m m' : Site}
    (h : ¬ Near (cube a n) J t ⌈J⌉₊ m m') :
    Unseen (latticeBox t ⌈J⌉₊) m m' p ∧ Unseen (cubeBox a n t ⌈J⌉₊) m m' p := by
  have hL : 0 < ⌈J⌉₊ := Nat.ceil_pos.2 (by linarith)
  have h1 : ∀ c, Btw m m' c → ∀ x ∈ latticeBox t ⌈J⌉₊ c, p x = 0 := by
    intro c hc x hx
    funext i
    by_contra h0
    exact h ⟨c, hc, x, hx, hp x i h0⟩
  refine ⟨h1, fun c hc x hx => ?_⟩
  funext i
  by_contra h0
  have hx' := mem_lattice_of_margin hL hx (margin_far hJ (hp x i h0))
  exact h0 (congrFun (h1 c hc x hx') i)

/-! ### Sums over the pairs of boxes -/

lemma finsum_offset {h : Site → Site → ℝ} {Fm : Finset Site} (k : Site) (h0 : ∀ m ∉ Fm, h m (m + k) = 0) :
    ∑ᶠ m : Site, h m (m + k) = ∑ m ∈ Fm, h m (m + k) := by
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  by_contra hc
  exact hm (h0 m hc)

lemma finsum_pairs {h : Site → Site → ℝ} {Fm Kk : Finset Site} (h0 : ∀ m m', m ∉ Fm ∨ m' - m ∉ Kk → h m m' = 0) :
    ∑ᶠ mm' : Site × Site, h mm'.1 mm'.2 = ∑ k ∈ Kk, ∑ m ∈ Fm, h m (m + k) := by
  have hinj : Set.InjOn (fun b : Site × Site => (b.2, b.2 + b.1)) (Kk ×ˢ Fm : Finset (Site × Site)) := by
    rintro ⟨k, m⟩ _ ⟨k', m'⟩ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [add_left_cancel e]
  rw [finsum_eq_sum_of_support_subset _ (s := (Kk ×ˢ Fm).image fun b => (b.2, b.2 + b.1)), Finset.sum_image hinj,
    Finset.sum_product]
  intro mm hmm
  have h1 : mm.1 ∈ Fm ∧ mm.2 - mm.1 ∈ Kk := by
    by_contra hc
    exact hmm (h0 _ _ (not_and_or.1 hc))
  refine Finset.mem_image.2 ⟨(mm.2 - mm.1, mm.1), Finset.mem_product.2 ⟨h1.2, h1.1⟩, ?_⟩
  exact Prod.ext rfl (add_sub_cancel _ _)

lemma cubeBox_eq_empty {m : Site}
    (h : m ∉ Fintype.piFinset fun i => Finset.Icc (sideLo (a i) (t i) n L) (sideHi (a i) (t i) n L)) :
    cubeBox a n t L m = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => h (Fintype.mem_piFinset.2 fun i => ?_)
  have h1 := Fintype.mem_piFinset.1 hx i
  unfold sideInterval at h1
  by_cases hc : sideLo (a i) (t i) n L ≤ m i ∧ m i ≤ sideHi (a i) (t i) n L
  · exact Finset.mem_Icc.2 hc
  · rw [ite_eq_right hc] at h1
    exact absurd h1 (Finset.notMem_empty _)

/-! ### The stationary form reads only the internal values of the second field -/

lemma stat_term_intl (hJ : 1000 ≤ J) (hp : ∀ x c, p x c ≠ 0 → FarIn (cube a n) J x) (ω : Input M) (m m' : Site) :
    let T := fun q => meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t m m') q m m'
    T (p' + p) - T (p' - p) = T (intl (cube a n) p' + p) - T (intl (cube a n) p' - p) := by
  intro T
  by_cases hd : J ^ (0.1 : ℝ) < (supDist m' m : ℝ)
  · have h0 : ∀ q, T q = 0 := fun q => by
      change meansTerm J _ (statBlock sol E J ω t m m') q m m' = 0
      rw [block_far hd]
      exact term_zero_block
    rw [h0, h0, h0, h0]
  by_cases hn : Near (cube a n) J t ⌈J⌉₊ m m'
  swap
  · have hu := (unseen_of_not_near hJ hp hn).1
    change (meansTerm J _ _ (p' + p) m m' - meansTerm J _ _ (p' - p) m m') =
      meansTerm J _ _ (intl (cube a n) p' + p) m m' - meansTerm J _ _ (intl (cube a n) p' - p) m m'
    rw [term_polar_zero hu, term_polar_zero hu]
  have hb : ∀ c, Btw m m' c → latticeBox t ⌈J⌉₊ c ⊆ cube a n := fun c hc =>
    (near_boxes hJ (not_lt.1 hd) hn c hc).2
  change (meansTerm J _ _ (p' + p) m m' - meansTerm J _ _ (p' - p) m m') =
    meansTerm J _ _ (intl (cube a n) p' + p) m m' - meansTerm J _ _ (intl (cube a n) p' - p) m m'
  rw [term_congr_field hb _ (agreeInt_add p), term_congr_field hb _ (agreeInt_sub p)]

/-- The diagonal part of the stationary form on a field supported in the cube. -/
lemma stat_diag (ω : Input M) {q : EdgeScalarField Site} (hq : ∀ x ∉ Λ, ∀ c, q x c = 0) :
    ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * q x (some i) ^ 2) + q x none ^ 2) =
      ∑ x ∈ Λ, ((∑ i : Fin 3, ω.1 x i * q x (some i) ^ 2) + q x none ^ 2) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra h
  refine hx ?_
  simp [hq x h]

lemma statQuadB_eq (ω : Input M) {q : EdgeScalarField Site} (hq : ∀ x ∉ Λ, ∀ c, q x c = 0)
    {F K : Finset Site} {t : Site}
    (hF : ∀ (sol : UpperSolMap M) (E : ℝ) (ω : Input M) (q : EdgeScalarField Site), (∀ x ∉ Λ, ∀ a, q x a = 0) →
      ∀ m m', m ∉ F ∨ m' - m ∉ K → meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t m m') q m m' = 0) :
    (Function.support fun mm' : Site × Site =>
      meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm'.1 mm'.2) q mm'.1 mm'.2).Finite := by
  refine ((F ×ˢ K).image fun b => (b.1, b.1 + b.2)).finite_toSet.subset fun mm hmm => ?_
  have h1 : mm.1 ∈ F ∧ mm.2 - mm.1 ∈ K := by
    by_contra hc
    exact hmm (hF sol E ω q hq _ _ (not_and_or.1 hc))
  refine Finset.mem_image.2 ⟨(mm.1, mm.2 - mm.1), Finset.mem_product.2 h1, ?_⟩
  exact Prod.ext rfl (add_sub_cancel _ _)

lemma supp_add {p q : EdgeScalarField Site} (hp : ∀ x ∉ Λ, ∀ c, p x c = 0) (hq : ∀ x ∉ Λ, ∀ c, q x c = 0) :
    (∀ x ∉ Λ, ∀ c, (p + q) x c = 0) ∧ ∀ x ∉ Λ, ∀ c, (p - q) x c = 0 := by
  constructor <;> intro x hx c
  · rw [Pi.add_apply, Pi.add_apply, hp x hx, hq x hx, add_zero]
  · rw [Pi.sub_apply, Pi.sub_apply, hp x hx, hq x hx, sub_zero]

lemma statFormB_intl (hJ : 1000 ≤ J) (hp : ∀ x c, p x c ≠ 0 → FarIn (cube a n) J x)
    (hp' : ∀ x c, p' x c ≠ 0 → x ∈ cube a n) :
    statFormB sol E J (cf, w) p' p = statFormB sol E J (cf, w) (intl (cube a n) p') p := by
  have h0 : ∀ x ∉ cube a n, ∀ c, p x c = 0 := fun x hx c => by
    by_contra h
    exact hx (hp x c h).1
  have h0' : ∀ x ∉ cube a n, ∀ c, p' x c = 0 := fun x hx c => by
    by_contra h
    exact hx (hp' x c h)
  have h0'' : ∀ x ∉ cube a n, ∀ c, intl (cube a n) p' x c = 0 := fun x hx c => intl_off hx c
  have s1 := supp_add h0' h0
  have s2 := supp_add h0'' h0
  have hdiag : ∀ ω : Input M,
      (∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * (p' + p) x (some i) ^ 2) + (p' + p) x none ^ 2)) -
        (∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * (p' - p) x (some i) ^ 2) + (p' - p) x none ^ 2)) =
      (∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * (intl (cube a n) p' + p) x (some i) ^ 2) +
          (intl (cube a n) p' + p) x none ^ 2)) -
        ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * (intl (cube a n) p' - p) x (some i) ^ 2) +
          (intl (cube a n) p' - p) x none ^ 2) := by
    classical
    intro ω
    rw [stat_diag ω s1.1, stat_diag ω s1.2, stat_diag ω s2.1, stat_diag ω s2.2, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_sub_add_comm, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      by_cases hi : x + coordVec i ∈ cube a n
      · rw [intl_apply, ite_eq_left ⟨hx, fun j e => Option.some.inj e ▸ hi⟩]
      · have hz : p x (some i) = 0 := by
          by_contra h
          exact hi ((hp x _ h).add_coordVec hJ i)
        rw [hz, intl_apply, ite_eq_right fun hh => hi (hh.2 i rfl)]
        ring
    · simp only [Pi.add_apply, Pi.sub_apply]
      rw [intl_apply, ite_eq_left ⟨hx, fun j e => by cases e⟩]
  have hterms : ∀ t : Site,
      (∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J (cf, w) t mm'.1 mm'.2) (p' + p)
          mm'.1 mm'.2) -
        (∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J (cf, w) t mm'.1 mm'.2) (p' - p)
          mm'.1 mm'.2) =
      (∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J (cf, w) t mm'.1 mm'.2)
          (intl (cube a n) p' + p) mm'.1 mm'.2) -
        ∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J (cf, w) t mm'.1 mm'.2)
          (intl (cube a n) p' - p) mm'.1 mm'.2 := by
    intro t
    obtain ⟨F, K, hF⟩ := exists_seen (M := M) J t ⌈J⌉₊ (cube a n)
    rw [← finsum_sub_distrib (statQuadB_eq (cf, w) s1.1 hF) (statQuadB_eq (cf, w) s1.2 hF),
      ← finsum_sub_distrib (statQuadB_eq (cf, w) s2.1 hF) (statQuadB_eq (cf, w) s2.2 hF)]
    exact finsum_congr fun mm => stat_term_intl hJ hp (cf, w) mm.1 mm.2
  have key : ∀ A B C D c A' B' C' D' : ℝ, A - B = A' - B' → C - D = C' - D' →
      (A + c * C - (B + c * D)) / 4 = (A' + c * C' - (B' + c * D')) / 4 := by
    intro A B C D c A' B' C' D' h1 h2
    have e : ∀ A B C D : ℝ, A + c * C - (B + c * D) = (A - B) + c * (C - D) := fun _ _ _ _ => by ring
    rw [e, e A' B', h1, h2]
  unfold statFormB polarize statQuadB
  refine key _ _ _ _ _ _ _ _ _ (hdiag (cf, w)) ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => hterms t

/-! ### The cube form -/

lemma cubeQuadB_intl {q q' : EdgeScalarField Site} (h : AgreeInt (cube a n) q q') (hL : 0 < ⌈J⌉₊) :
    cubeQuadB cf a n J R q = cubeQuadB cf a n J R q' := by
  have h1 : cubeDiagForm cf (cube a n) q = cubeDiagForm cf (cube a n) q' := by
    unfold cubeDiagForm
    refine Finset.sum_congr rfl fun x hx => ?_
    have e : ∀ i : Fin 3, (if x + coordVec i ∈ cube a n then cf x i * q x (some i) ^ 2 else 0) =
        if x + coordVec i ∈ cube a n then cf x i * q' x (some i) ^ 2 else 0 := fun i => by
      split_ifs with hi
      · rw [(h x hx).2 i hi]
      · rfl
    rw [(h x hx).1, Finset.sum_congr rfl fun i _ => e i]
  have h2 : ∀ (t : Site) (mm : Site × Site), meansTerm J (cubeBox a n t ⌈J⌉₊) R q mm.1 mm.2 =
      meansTerm J (cubeBox a n t ⌈J⌉₊) R q' mm.1 mm.2 := fun t mm =>
    term_congr_field (Λ := cube a n) (fun c _ => cubeBox_subset a t n _ hL c) R h
  unfold cubeQuadB
  rw [h1, Finset.sum_congr rfl fun t _ => finsum_congr (h2 t)]

/-- The diagonal parts of the two forms agree on fields with no value on the bonds leaving the cube. -/
lemma diag_eq {q : EdgeScalarField Site} (hq : ∀ x ∉ Λ, ∀ c, q x c = 0)
    (hb : ∀ x ∈ Λ, ∀ i : Fin 3, x + coordVec i ∉ Λ → q x (some i) = 0) :
    cubeDiagForm cf Λ q = ∑ᶠ x : Site, ((∑ i : Fin 3, cf x i * q x (some i) ^ 2) + q x none ^ 2) := by
  rw [stat_diag (M := 1) (cf, fun _ => 0) hq]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · rw [hb x hx i hi]
    ring

/-! ### The comparison -/

open Classical in
/-- The difference of the two blocks for the pair of boxes `(m, m + k)`, if it is seen from far inside; zero otherwise. -/
noncomputable def diffAt (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (Λ : Finset Site) (R : Site → Site → ℝ)
    (t k m x y : Site) : ℝ :=
  if y ∈ latticeBox t ⌈J⌉₊ (m + k) ∧ Near Λ J t ⌈J⌉₊ m (m + k) then
    R x y - statBlock sol E J ω t m (m + k) x y else 0

/-- The difference of the two blocks at the offset `k`, as one site matrix. -/
noncomputable def diffBlock (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (Λ : Finset Site) (R : Site → Site → ℝ)
    (t k : Site) : Site → Site → ℝ :=
  fun x y => diffAt sol E J ω Λ R t k (boxIndex t ⌈J⌉₊ x) x y

lemma diffBlock_of_near {ω : Input M} {t k m x y : Site} (hx : x ∈ latticeBox t ⌈J⌉₊ m)
    (hy : y ∈ latticeBox t ⌈J⌉₊ (m + k)) (h : Near Λ J t ⌈J⌉₊ m (m + k)) :
    diffBlock sol E J ω Λ R t k x y = R x y - statBlock sol E J ω t m (m + k) x y := by
  unfold diffBlock diffAt
  rw [boxIndex_of_mem hx]
  exact ite_eq_left ⟨hy, h⟩

lemma diffBlock_of_not_near {ω : Input M} {t k m x y : Site} (hx : x ∈ latticeBox t ⌈J⌉₊ m)
    (h : ¬ Near Λ J t ⌈J⌉₊ m (m + k)) : diffBlock sol E J ω Λ R t k x y = 0 := by
  unfold diffBlock diffAt
  rw [boxIndex_of_mem hx]
  exact ite_eq_right fun hh => h hh.2

lemma matOpNorm_of_zero {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (h : ∀ x y, A x y = 0) :
    matOpNorm A = 0 := by
  have e : A = 0 := by
    ext x y
    exact h x y
  rw [e]
  simp [matOpNorm]

/-- The block norm of the difference block. -/
lemma diffBlock_norm {ω : Input M} {t k m : Site} (hδ : 0 ≤ δ)
    (h : Near Λ J t ⌈J⌉₊ m (m + k) → matOpNorm (Matrix.of fun x y :
      (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ (m + k) : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ (m + k) then
          R x.1 y.1 - statBlock sol E J ω t m (m + k) x.1 y.1 else 0) ≤ δ) :
    matOpNorm (Matrix.of fun x y : (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ (m + k) : Finset Site) =>
      if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ (m + k) then
        diffBlock sol E J ω Λ R t k x.1 y.1 else 0) ≤ δ := by
  by_cases hn : Near Λ J t ⌈J⌉₊ m (m + k)
  · refine le_of_eq_of_le (congrArg matOpNorm ?_) (h hn)
    ext x y
    rw [Matrix.of_apply, Matrix.of_apply]
    split_ifs with hxy
    · exact diffBlock_of_near hxy.1 hxy.2 hn
    · rfl
  · refine le_of_eq_of_le (matOpNorm_of_zero fun x y => ?_) hδ
    rw [Matrix.of_apply]
    split_ifs with hxy
    · exact diffBlock_of_not_near hxy.1 hn
    · rfl

lemma diffBlock_term {ω : Input M} {t k m : Site} [Decidable (Near Λ J t ⌈J⌉₊ m (m + k))]
    (q : EdgeScalarField Site) :
    meansTerm J (latticeBox t ⌈J⌉₊) (diffBlock sol E J ω Λ R t k) q m (m + k) =
      if Near Λ J t ⌈J⌉₊ m (m + k) then
        meansTerm J (latticeBox t ⌈J⌉₊) R q m (m + k) -
          meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t m (m + k)) q m (m + k)
      else 0 := by
  split_ifs with hn
  · rw [← term_sub_block]
    exact term_congr_block (fun x hx y hy => diffBlock_of_near hx hy hn) q
  · rw [term_congr_block (R' := fun _ _ => 0) (fun x hx y _ => diffBlock_of_not_near hx hn) q, term_zero_block]

/-- The offsets of the retained pairs: their count and size (`|k|_∞ ≤ J^{0.1}`). -/
lemma retained_sum (hJ : 1000 ≤ J) (K : Finset Site) :
    ∑ k ∈ K with (supDist k 0 : ℝ) ≤ J ^ (0.1 : ℝ), (1 + Site.norm k) ^ 2 ≤ 243 * J := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set u : ℝ := J ^ (0.1 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hJ1 (by norm_num)
  set N : ℕ := ⌊u⌋₊ with hN
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hcoord : ∀ k : Site, (supDist k 0 : ℝ) ≤ u → ∀ i, (k i).natAbs ≤ N := by
    intro k hk i
    refine Nat.le_floor (le_trans ?_ hk)
    have h1 : (k i - (0 : Site) i).natAbs ≤ supDist k 0 :=
      Finset.le_sup (f := fun j => (k j - (0 : Site) j).natAbs) (Finset.mem_univ i)
    rw [Pi.zero_apply, sub_zero] at h1
    exact_mod_cast h1
  have hsub : (K.filter fun k => (supDist k 0 : ℝ) ≤ u) ⊆
      Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N := by
    intro k hk
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have := hcoord k (Finset.mem_filter.1 hk).2 i
    omega
  have hterm : ∀ k ∈ K.filter fun k => (supDist k 0 : ℝ) ≤ u, (1 + Site.norm k) ^ 2 ≤ (3 * u) ^ 2 := by
    intro k hk
    have hc : ∀ i, |(k i : ℝ)| ≤ u := by
      intro i
      refine le_trans ?_ hNu
      have := hcoord k (Finset.mem_filter.1 hk).2 i
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast this
    have hn : Site.norm k ≤ 2 * u := by
      have h1 : Site.norm k ^ 2 ≤ (2 * u) ^ 2 := by
        unfold Site.norm
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have h2 : ∀ i, Site.toE k i ^ 2 ≤ u ^ 2 := fun i => by
          change (k i : ℝ) ^ 2 ≤ u ^ 2
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
        nlinarith [h2 0, h2 1, h2 2, sq_nonneg u]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (site_norm_nonneg k)) (by linarith) 2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((K.filter fun k => (supDist k 0 : ℝ) ≤ u).card : ℝ) ≤ (3 * u) ^ 3 := by
    have h1 := Finset.card_le_card hsub
    have h2 : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N).card = (2 * N + 1) ^ 3 := by
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      congr 1
      omega
    rw [h2] at h1
    refine le_trans (Nat.cast_le.2 h1) ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans ?_
  have h5 : u ^ 5 ≤ J := by
    have e : u ^ 5 = J ^ (0.5 : ℝ) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
      norm_num
    rw [e]
    conv_rhs => rw [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have e : (3 * u) ^ 3 * (3 * u) ^ 2 = 243 * u ^ 5 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h5 (by norm_num)

/-- The weight of an omitted offset is small. -/
lemma omitted_weight (hJ : 1000 ≤ J) {k : Site} (hk : J ^ (0.1 : ℝ) < (supDist k 0 : ℝ)) :
    (1 + Site.norm k) ^ (-(200 : ℝ)) ≤ J ^ (-(20 : ℝ)) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have h1 : (supDist k 0 : ℝ) ≤ Site.norm k := by
    have h2 : supDist k 0 ≤ ⌊Site.norm k⌋₊ := by
      refine Finset.sup_le fun i _ => Nat.le_floor ?_
      rw [Pi.zero_apply, sub_zero, Nat.cast_natAbs, Int.cast_abs]
      exact coord_le_norm k i
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (site_norm_nonneg k))
  have h3 : J ^ (0.1 : ℝ) ≤ 1 + Site.norm k := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h3 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul hJ0.le]
  norm_num

/-- **The comparison of the forms** ((16.19), proof of Lemma 16.7): if the two blocks of every retained seen pair differ by at
most `4J^{-4}` and the blocks of the cube decay, then the two forms differ by `CJ^{-3}`. -/
lemma forms_close (hRec : QD.M11Reconstruction.Stmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (J : ℝ), 1000 ≤ J →
    ∀ (sol : UpperSolMap M) (E : ℝ) (cf : Cond) (w : LatticeDirection M → ℝ) (a : Site) (n : ℕ), ⌈J⌉₊ ≤ n →
    ∀ (R : Site → Site → ℝ) (CF : ℝ), 0 ≤ CF →
    (∀ t ∈ partitionTranslates ⌈J⌉₊, ∀ m m' : Site, (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ) →
      Near (cube a n) J t ⌈J⌉₊ m m' →
      matOpNorm (Matrix.of fun x y : (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ m' : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          R x.1 y.1 - statBlock sol E J (cf, w) t m m' x.1 y.1 else 0) ≤ 4 * J⁻¹ ^ 4) →
    (∀ t ∈ partitionTranslates ⌈J⌉₊, ∀ m k : Site,
      matOpNorm (Matrix.of fun x y : (cubeBox a n t ⌈J⌉₊ m ∪ cubeBox a n t ⌈J⌉₊ (m + k) : Finset Site) =>
        if x.1 ∈ cubeBox a n t ⌈J⌉₊ m ∧ y.1 ∈ cubeBox a n t ⌈J⌉₊ (m + k) then R x.1 y.1 else 0) ≤
        CF * (1 + Site.norm k) ^ (-(200 : ℝ))) →
    ∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → FarIn (cube a n) J x) → (∀ x c, p' x c ≠ 0 → x ∈ cube a n) →
      |polarize (cubeQuadB cf a n J R) p' p - statFormB sol E J (cf, w) p' p| ≤
        C * (1 + CF) * J ^ (-3 : ℝ) * cN (cube a n) p' * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) := by
  obtain ⟨Cr, hrec⟩ := hRec
  obtain ⟨S, hS0, hS⟩ := sum_offsets_le
  refine ⟨|Cr| * (972 + S), mul_nonneg (abs_nonneg _) (by linarith), ?_⟩
  intro M J hJ sol E cf w a n hn R CF hCF hpair hR p p' hp hp'
  classical
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hL : 0 < ⌈J⌉₊ := Nat.ceil_pos.2 hJ0
  set L := ⌈J⌉₊ with hLdef
  set Λ := cube a n with hΛ
  set q := intl Λ p' with hq
  set Np := √(∑ᶠ x : Site, ∑ c, p x c ^ 2) with hNp
  set δ : ℝ := 4 * J⁻¹ ^ 4 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h0 : ∀ x ∉ Λ, ∀ c, p x c = 0 := fun x hx c => by
    by_contra h
    exact hx (hp x c h).1
  have h0q : ∀ x ∉ Λ, ∀ c, q x c = 0 := fun x hx c => intl_off hx c
  have hpin : ∀ x c, p x c ≠ 0 → x ∈ Λ := fun x c h => (hp x c h).1
  have sq := supp_add h0q h0
  -- only the internal values of the second field are read
  have hC1 : polarize (cubeQuadB cf a n J R) p' p = polarize (cubeQuadB cf a n J R) q p := by
    unfold polarize
    rw [cubeQuadB_intl (agreeInt_add p) hL, cubeQuadB_intl (agreeInt_sub p) hL]
  rw [hC1, statFormB_intl hJ hp hp']
  change |polarize (cubeQuadB cf a n J R) q p - statFormB sol E J (cf, w) q p| ≤ _
  -- the diagonal parts
  have hbond : (∀ x ∈ Λ, ∀ i : Fin 3, x + coordVec i ∉ Λ → (q + p) x (some i) = 0) ∧
      ∀ x ∈ Λ, ∀ i : Fin 3, x + coordVec i ∉ Λ → (q - p) x (some i) = 0 := by
    have h1 : ∀ x ∈ Λ, ∀ i : Fin 3, x + coordVec i ∉ Λ → q x (some i) = 0 ∧ p x (some i) = 0 := by
      intro x _ i hi
      refine ⟨?_, ?_⟩
      · rw [hq, intl_apply, ite_eq_right fun hh => hi (hh.2 i rfl)]
      · by_contra h
        exact hi ((hp x _ h).add_coordVec hJ i)
    constructor <;> intro x hx i hi
    · rw [Pi.add_apply, Pi.add_apply, (h1 x hx i hi).1, (h1 x hx i hi).2, add_zero]
    · rw [Pi.sub_apply, Pi.sub_apply, (h1 x hx i hi).1, (h1 x hx i hi).2, sub_zero]
  -- the terms
  set TC : Site → EdgeScalarField Site → Site → Site → ℝ := fun t f m m' =>
    meansTerm J (cubeBox a n t L) R f m m' with hTC
  set TS : Site → EdgeScalarField Site → Site → Site → ℝ := fun t f m m' =>
    meansTerm J (latticeBox t L) (statBlock sol E J (cf, w) t m m') f m m' with hTS
  set Δ : Site → Site → Site → ℝ := fun t m m' => (TC t (q + p) m m' - TC t (q - p) m m') -
    (TS t (q + p) m m' - TS t (q - p) m m') with hΔ
  -- the finite sets of box indices
  have hfin : ∀ t : Site, ∃ Fm Kk : Finset Site,
      (∀ (f : EdgeScalarField Site) m m', m ∉ Fm ∨ m' - m ∉ Kk → TC t f m m' = 0) ∧
      (∀ f : EdgeScalarField Site, (∀ x ∉ Λ, ∀ c, f x c = 0) → ∀ m m', m ∉ Fm ∨ m' - m ∉ Kk → TS t f m m' = 0) ∧
      ∀ m ∉ Fm, cubeBox a n t L m = ∅ := by
    intro t
    obtain ⟨F, K, hF⟩ := exists_seen (M := M) J t L Λ
    set B : Finset Site := Fintype.piFinset fun i => Finset.Icc (sideLo (a i) (t i) n L) (sideHi (a i) (t i) n L)
    refine ⟨B ∪ F, K ∪ Finset.image₂ (fun b b' => b' - b) B B, fun f m m' h => ?_, fun f hf m m' h => ?_,
      fun m hm => cubeBox_eq_empty fun hb => hm (Finset.mem_union_left _ hb)⟩
    · refine term_empty ?_ _ _
      by_contra hc
      rw [not_or] at hc
      have hm : m ∈ B := by
        by_contra hb
        exact hc.1 (cubeBox_eq_empty hb)
      have hm' : m' ∈ B := by
        by_contra hb
        exact hc.2 (cubeBox_eq_empty hb)
      rcases h with h | h
      · exact h (Finset.mem_union_left _ hm)
      · exact h (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hm hm'))
    · refine hF sol E (cf, w) f hf m m' ?_
      rcases h with h | h
      · exact Or.inl fun hh => h (Finset.mem_union_right _ hh)
      · exact Or.inr fun hh => h (Finset.mem_union_left _ hh)
  -- the bound at one translate
  set b : Site → ℝ := fun k => (if (supDist k 0 : ℝ) ≤ J ^ (0.1 : ℝ) then (1 + Site.norm k) ^ 2 * δ else 0) +
    CF * ((1 + Site.norm k) ^ 2 * min (J ^ (-(20 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))) with hb
  have hbsum : ∀ K : Finset Site, ∑ k ∈ K, b k ≤ (972 + CF * S) * J ^ (-3 : ℝ) := by
    intro K
    have e3 : J ^ (-3 : ℝ) = J⁻¹ ^ 3 := by exact_mod_cast rpow_neg_nat hJ0.le 3
    rw [hb, Finset.sum_add_distrib, add_mul]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter, ← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (retained_sum hJ K) hδ0).trans_eq ?_
      rw [e3, hδ]
      have : J * J⁻¹ ^ 4 = J⁻¹ ^ 3 := by
        rw [pow_succ' J⁻¹ 3, mul_inv_cancel_left₀ hJ0.ne']
      rw [← this]
      ring
    · rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hS K _ (Real.rpow_nonneg hJ0.le _)).trans
        (mul_le_mul_of_nonneg_left ?_ hS0)) hCF
      rw [← Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have htrans : ∀ t ∈ partitionTranslates L,
      |((∑ᶠ mm' : Site × Site, TC t (q + p) mm'.1 mm'.2) - ∑ᶠ mm' : Site × Site, TC t (q - p) mm'.1 mm'.2) -
        ((∑ᶠ mm' : Site × Site, TS t (q + p) mm'.1 mm'.2) - ∑ᶠ mm' : Site × Site, TS t (q - p) mm'.1 mm'.2)| ≤
        4 * J ^ 2 * |Cr| * ((972 + CF * S) * J ^ (-3 : ℝ)) * cN Λ p' * Np := by
    intro t ht
    obtain ⟨Fm, Kk, hfc, hfs, hfe⟩ := hfin t
    have hsum : ((∑ᶠ mm' : Site × Site, TC t (q + p) mm'.1 mm'.2) -
          ∑ᶠ mm' : Site × Site, TC t (q - p) mm'.1 mm'.2) -
        ((∑ᶠ mm' : Site × Site, TS t (q + p) mm'.1 mm'.2) - ∑ᶠ mm' : Site × Site, TS t (q - p) mm'.1 mm'.2) =
        ∑ k ∈ Kk, ∑ m ∈ Fm, Δ t m (m + k) := by
      rw [finsum_pairs (h := TC t (q + p)) (hfc _), finsum_pairs (h := TC t (q - p)) (hfc _),
        finsum_pairs (h := TS t (q + p)) (hfs _ sq.1), finsum_pairs (h := TS t (q - p)) (hfs _ sq.2)]
      simp only [hΔ, Finset.sum_sub_distrib]
    have hk : ∀ k ∈ Kk, |∑ m ∈ Fm, Δ t m (m + k)| ≤ 4 * J ^ 2 * |Cr| * b k * cN Λ p' * Np := by
      intro k _
      have hN0 : 0 ≤ cN Λ p' := Real.sqrt_nonneg _
      have hNp0 : 0 ≤ Np := Real.sqrt_nonneg _
      have hw0 : 0 ≤ (1 + Site.norm k) ^ 2 := sq_nonneg _
      have hsn : 0 ≤ 1 + Site.norm k := add_nonneg zero_le_one (site_norm_nonneg k)
      have hmin0 : 0 ≤ min (J ^ (-(20 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) :=
        le_min (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hsn _)
      have hsup : supDist (0 + k) 0 = supDist k 0 := by rw [zero_add]
      have hsupm : ∀ m : Site, supDist (m + k) m = supDist k 0 := fun m => by
        unfold supDist
        simp
      have e2 : J ^ (-2 : ℤ) * J ^ 2 = 1 := by
        rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero _ hJ0.ne')]
      have hpol : ∀ (boxes : Site → Finset Site) (Rb : Site → Site → ℝ),
          (∀ f, f = q + p ∨ f = q - p → ∀ m ∉ Fm, meansTerm J boxes Rb f m (m + k) = 0) →
          (∑ m ∈ Fm, meansTerm J boxes Rb (q + p) m (m + k)) -
            (∑ m ∈ Fm, meansTerm J boxes Rb (q - p) m (m + k)) =
          4 * J ^ 2 * polarize (fun f => J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J boxes Rb f m (m + k)) q p := by
        intro boxes Rb hz
        unfold polarize
        simp only
        rw [finsum_offset (h := meansTerm J boxes Rb (q + p)) k (hz _ (Or.inl rfl)),
          finsum_offset (h := meansTerm J boxes Rb (q - p)) k (hz _ (Or.inr rfl))]
        set X := ∑ m ∈ Fm, meansTerm J boxes Rb (q + p) m (m + k)
        set Y := ∑ m ∈ Fm, meansTerm J boxes Rb (q - p) m (m + k)
        have e : 4 * J ^ 2 * ((J ^ (-2 : ℤ) * X - J ^ (-2 : ℤ) * Y) / 4) = (J ^ (-2 : ℤ) * J ^ 2) * (X - Y) := by
          ring
        rw [e, e2, one_mul]
      have habs : ∀ (P K : ℝ), |P| ≤ Cr * (1 + Site.norm k) ^ 2 * K * cN Λ p' * Np → 0 ≤ K →
          (1 + Site.norm k) ^ 2 * K ≤ b k → |4 * J ^ 2 * P| ≤ 4 * J ^ 2 * |Cr| * b k * cN Λ p' * Np := by
        intro P K hP hK hKb
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * J ^ 2)]
        have h1 : |P| ≤ |Cr| * b k * cN Λ p' * Np := by
          refine hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0) hNp0)
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hw0 hK)).trans
            (mul_le_mul_of_nonneg_left hKb (abs_nonneg _))
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      by_cases hret : (supDist k 0 : ℝ) ≤ J ^ (0.1 : ℝ)
      · have hm : ∀ m, Δ t m (m + k) =
            meansTerm J (latticeBox t L) (diffBlock sol E J (cf, w) Λ R t k) (q + p) m (m + k) -
              meansTerm J (latticeBox t L) (diffBlock sol E J (cf, w) Λ R t k) (q - p) m (m + k) := by
          intro m
          have hd : (supDist (m + k) m : ℝ) ≤ J ^ (0.1 : ℝ) := by rwa [hsupm]
          rw [diffBlock_term, diffBlock_term]
          by_cases hnear : Near Λ J t L m (m + k)
          · rw [ite_eq_left hnear, ite_eq_left hnear]
            have hboxes := near_boxes hJ hd hnear
            have hcube : ∀ f, TC t f m (m + k) = meansTerm J (latticeBox t L) R f m (m + k) := fun f =>
              term_congr_boxes (fun c hc => (hboxes c hc).1) R f
            simp only [hΔ, hcube]
            simp only [hTS]
            ring
          · rw [ite_eq_right hnear, ite_eq_right hnear, sub_zero]
            obtain ⟨hu, huc⟩ := unseen_of_not_near hJ hp hnear
            have h1 : TC t (q + p) m (m + k) - TC t (q - p) m (m + k) = 0 := term_polar_zero huc R q
            have h2 : TS t (q + p) m (m + k) - TS t (q - p) m (m + k) = 0 := term_polar_zero hu _ q
            simp only [hΔ, h1, h2, sub_zero]
        have hz : ∀ f : EdgeScalarField Site, f = q + p ∨ f = q - p → ∀ m ∉ Fm,
            meansTerm J (latticeBox t L) (diffBlock sol E J (cf, w) Λ R t k) f m (m + k) = 0 := by
          intro f _ m hmF
          rw [diffBlock_term, ite_eq_right]
          intro hnear
          have hd : (supDist (m + k) m : ℝ) ≤ J ^ (0.1 : ℝ) := by rwa [hsupm]
          have h1 := (near_boxes hJ hd hnear m (btw_left _ _)).1
          rw [hfe m hmF] at h1
          exact (latticeBox_nonempty t hL m).ne_empty h1.symm
        rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_sub_distrib, hpol _ _ hz]
        have hr := (hrec J hJ1 t k (diffBlock sol E J (cf, w) Λ R t k) δ).2
          (fun m => diffBlock_norm hδ0 fun hnear => hpair t ht m (m + k) (by rwa [hsupm]) hnear)
          q p ((Λ : Set Site).toFinite.subset support_intl_sq) (by
            refine (Λ : Set Site).toFinite.subset fun x hx => ?_
            by_contra hc
            exact hx (Finset.sum_eq_zero fun c _ => by rw [h0 x hc c, zero_pow two_ne_zero]))
        rw [hq, norm_intl] at hr
        refine habs _ δ (by rw [hq]; exact hr) hδ0 ?_
        simp only [hb, ite_eq_left hret]
        exact le_add_of_nonneg_right (mul_nonneg hCF (mul_nonneg hw0 hmin0))
      · have hfar : J ^ (0.1 : ℝ) < (supDist k 0 : ℝ) := not_le.1 hret
        have hm : ∀ m, Δ t m (m + k) = TC t (q + p) m (m + k) - TC t (q - p) m (m + k) := by
          intro m
          have hz : ∀ f, TS t f m (m + k) = 0 := fun f => by
            change meansTerm J _ (statBlock sol E J (cf, w) t m (m + k)) f m (m + k) = 0
            rw [block_far (by rwa [hsupm])]
            exact term_zero_block
          simp only [hΔ, hz, sub_zero]
        have hz : ∀ f : EdgeScalarField Site, f = q + p ∨ f = q - p → ∀ m ∉ Fm,
            meansTerm J (cubeBox a n t L) R f m (m + k) = 0 := fun f _ m hmF =>
          term_empty (Or.inl (hfe m hmF)) _ _
        rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_sub_distrib]
        simp only [hTC]
        rw [hpol _ _ hz]
        have hKk : 0 ≤ CF * (1 + Site.norm k) ^ (-(200 : ℝ)) := mul_nonneg hCF (Real.rpow_nonneg hsn _)
        have hr := (hrec J hJ1 t k R (CF * (1 + Site.norm k) ^ (-(200 : ℝ)))).1 a n
          (fun m => hR t ht m k) q p
        have hN1 : cN Λ q = cN Λ p' := cN_intl
        have hr' : |polarize (fun f => J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J (cubeBox a n t L) R f m (m + k)) q p| ≤
            |Cr| * (1 + Site.norm k) ^ 2 * (CF * (1 + Site.norm k) ^ (-(200 : ℝ))) * cN Λ p' * Np := by
          refine hr.trans ?_
          change Cr * (1 + Site.norm k) ^ 2 * (CF * (1 + Site.norm k) ^ (-(200 : ℝ))) * cN Λ q * cN Λ p ≤ _
          rw [hN1]
          refine mul_le_mul ?_ (cN_le hpin) (Real.sqrt_nonneg _) ?_
          · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hw0) hKk) hN0
          · exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw0) hKk) hN0
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * J ^ 2)]
        have h1 : |polarize (fun f => J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J (cubeBox a n t L) R f m (m + k)) q p| ≤
            |Cr| * b k * cN Λ p' * Np := by
          refine hr'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0) hNp0)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hmin : min (J ^ (-(20 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) =
              (1 + Site.norm k) ^ (-(200 : ℝ)) := min_eq_right (omitted_weight hJ hfar)
          simp only [hb, ite_eq_right hret, zero_add, hmin]
          exact le_of_eq (by ring)
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbsum Kk) (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- assemble
  have hsplit : polarize (cubeQuadB cf a n J R) q p - statFormB sol E J (cf, w) q p =
      J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ * (∑ t ∈ partitionTranslates L,
        (((∑ᶠ mm' : Site × Site, TC t (q + p) mm'.1 mm'.2) - ∑ᶠ mm' : Site × Site, TC t (q - p) mm'.1 mm'.2) -
          ((∑ᶠ mm' : Site × Site, TS t (q + p) mm'.1 mm'.2) - ∑ᶠ mm' : Site × Site, TS t (q - p) mm'.1 mm'.2))) /
        4 := by
    have d1 := diag_eq (cf := cf) sq.1 hbond.1
    have d2 := diag_eq (cf := cf) sq.2 hbond.2
    unfold statFormB polarize cubeQuadB statQuadB
    simp only [d1, d2, Finset.sum_sub_distrib, hTC, hTS, ← hLdef, ← hΛ]
    ring
  have hcard : ((partitionTranslates L).card : ℝ) = (L : ℝ) ^ 3 := by
    rw [partitionTranslates, Fintype.card_piFinset_const, Int.card_Ico]
    simp
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 hL) 3
  have e2 : J ^ (-2 : ℝ) * J ^ 2 = 1 := by
    have : J ^ (-2 : ℝ) = J⁻¹ ^ 2 := by exact_mod_cast rpow_neg_nat hJ0.le 2
    rw [this, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hJ0.ne')]
  have hJm : 0 ≤ J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ := mul_nonneg (Real.rpow_nonneg hJ0.le _) (inv_nonneg.2 hL0.le)
  rw [hsplit, abs_div, abs_mul, abs_of_nonneg hJm, abs_of_pos (four_pos : (0 : ℝ) < 4)]
  set V := 4 * J ^ 2 * |Cr| * ((972 + CF * S) * J ^ (-3 : ℝ)) * cN Λ p' * Np with hV
  have htot := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum htrans)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at htot
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htot hJm) four_pos.le).trans ?_
  have e : J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3 * V) / 4 = J ^ (-2 : ℝ) * V / 4 := by
    rw [mul_assoc, inv_mul_cancel_left₀ hL0.ne']
  have e' : J ^ (-2 : ℝ) * V / 4 = |Cr| * (972 + CF * S) * J ^ (-3 : ℝ) * cN Λ p' * Np := by
    have h1 : J ^ (-2 : ℝ) * V / 4 =
        (J ^ (-2 : ℝ) * J ^ 2) * (|Cr| * (972 + CF * S) * J ^ (-3 : ℝ) * cN Λ p' * Np) := by
      rw [hV]
      ring
    rw [h1, e2, one_mul]
  rw [e, e']
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hJ0.le _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : 0 ≤ CF * 972 := mul_nonneg hCF (by norm_num)
  have h2 : (972 + S) * (1 + CF) = 972 + CF * S + (S + CF * 972) := by ring
  linarith

end QD.M11Interior
