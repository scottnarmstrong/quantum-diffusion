module

public import QD.Statements.M2.M2Cells
public import QD.Defs.M9.Tests
public import QD.Defs.M9.Replacement
public import QD.Lib.AuxRanks
public import QD.Lib.Cplx
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The blocks of the auxiliary partition and the expansion about cell means

(6.31) for a real symmetric matrix with zero row sums on the boxes `Q` (§14.10), the blocks `Y_{QQ'}`
as operators on `ℓ²(Λ)`, and the distances between boxes at a given offset.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

/-! ### Site functions on a set, and blocks -/

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The function equal to `c` on `Q` and `0` outside. -/
def cst (Q : Finset (Fin 3 → ℤ)) (c : ℝ) : Λ → ℝ :=
  fun x => if x.1 ∈ Q then c else 0

/-- The restriction of a site function to `Q`. -/
def restr (Q : Finset (Fin 3 → ℤ)) (f : Λ → ℝ) : Λ → ℝ :=
  fun x => if x.1 ∈ Q then f x else 0

/-- The block `Z_{QQ'}` as an operator on `ℓ²(Λ)`. -/
noncomputable def blk (Z : Matrix Λ Λ ℝ) (Q Q' : Finset (Fin 3 → ℤ)) :
    EuclideanSpace ℝ Λ →L[ℝ] EuclideanSpace ℝ Λ :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (rectRestrict Q Q' Z)

lemma norm_blk (Z : Matrix Λ Λ ℝ) (Q Q' : Finset (Fin 3 → ℤ)) : ‖blk Z Q Q'‖ = matOpNorm (rectRestrict Q Q' Z) :=
  rfl

lemma norm_sq_toLp (f : Λ → ℝ) : ‖WithLp.toLp 2 f‖ ^ 2 = ∑ x, f x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs]

/-- The pairing of a block with functions supported on its two boxes. -/
lemma inner_blk (Z : Matrix Λ Λ ℝ) {Q Q' : Finset (Fin 3 → ℤ)} {f g : Λ → ℝ} (hf : ∀ x : Λ, x.1 ∉ Q → f x = 0)
    (hg : ∀ x : Λ, x.1 ∉ Q' → g x = 0) :
    inner ℝ (WithLp.toLp 2 f) (blk Z Q Q' (WithLp.toLp 2 g)) = f ⬝ᵥ (Z *ᵥ g) := by
  rw [blk, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  unfold dotProduct Matrix.mulVec
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ∈ Q
  · congr 1
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y.1 ∈ Q'
    · simp [rectRestrict, hx, hy]
    · simp [hg y hy]
  · simp [hf x hx]

lemma cst_off {Q : Finset (Fin 3 → ℤ)} {c : ℝ} (x : Λ) (h : x.1 ∉ Q) : cst Q c x = 0 := ite_eq_right h

lemma restr_off {Q : Finset (Fin 3 → ℤ)} {f : Λ → ℝ} (x : Λ) (h : x.1 ∉ Q) : restr Q f x = 0 := ite_eq_right h

lemma res_off {Q : Finset (Fin 3 → ℤ)} {f : Λ → ℝ} {u : ℝ} (x : Λ) (h : x.1 ∉ Q) : cellResidual Q f u x = 0 :=
  ite_eq_right h

lemma sum_sum_filter (Z : Matrix Λ Λ ℝ) (Q Q' : Finset (Fin 3 → ℤ)) (g h : Λ → ℝ) :
    ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q', g x * Z x y * h y = restr Q g ⬝ᵥ (Z *ᵥ restr Q' h) := by
  unfold dotProduct Matrix.mulVec
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold restr
  split_ifs with hx
  · unfold dotProduct
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y.1 ∈ Q' <;> simp [hy, mul_assoc]
  · rw [zero_mul]

/-! ### The boxes of the partition -/

variable {J : ℝ} {a₀ : Fin 3 → ℤ} {n : ℕ} {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

lemma exists_auxBox (x : cube a₀ n) : ∃ I ∈ auxBoxes P, x.1 ∈ productBox I := by
  have hx : ∀ i, x.1 i ∈ Finset.Icc (a₀ i + 1) (a₀ i + n) := fun i =>
    mem_Icc.2 ((Lib.Box.mem_box_iff _ _ _).1 x.2 i)
  refine ⟨fun i => (P i).part (x.1 i), Fintype.mem_piFinset.2 fun i => (P i).part_mem.2 (hx i), ?_⟩
  exact Fintype.mem_piFinset.2 fun i => (P i).mem_part (hx i)

lemma sum_ite_auxBoxes (x : cube a₀ n) (F : (Fin 3 → Finset ℤ) → ℝ) {I₀ : Fin 3 → Finset ℤ} (h₀ : I₀ ∈ auxBoxes P)
    (hx : x.1 ∈ productBox I₀) : ∑ I ∈ auxBoxes P, (if x.1 ∈ productBox I then F I else 0) = F I₀ := by
  rw [sum_eq_single_of_mem I₀ h₀, ite_eq_left hx]
  intro I hI hne
  exact ite_eq_right fun h => hne (box_disjoint hI h₀ h hx)

lemma sum_restr (f : cube a₀ n → ℝ) (x : cube a₀ n) : ∑ I ∈ auxBoxes P, restr (productBox I) f x = f x := by
  obtain ⟨I₀, h₀, hx⟩ := exists_auxBox (P := P) x
  exact sum_ite_auxBoxes x (fun _ => f x) h₀ hx

lemma sum_norm_sq_restr (f : cube a₀ n → ℝ) :
    ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (restr (productBox I) f)‖ ^ 2 = ∑ x, f x ^ 2 := by
  simp_rw [norm_sq_toLp]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_restr (P := P) (fun y => f y ^ 2) x]
  refine sum_congr rfl fun I _ => ?_
  unfold restr
  split_ifs <;> ring

lemma sum_blocks_form (Z : Matrix (cube a₀ n) (cube a₀ n) ℝ) (f g : cube a₀ n → ℝ) :
    ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, inner ℝ (WithLp.toLp 2 (restr (productBox I) f))
        (blk Z (productBox I) (productBox I') (WithLp.toLp 2 (restr (productBox I') g))) = f ⬝ᵥ (Z *ᵥ g) := by
  have hf : ∑ I ∈ auxBoxes P, restr (productBox I) f = f := funext fun x => by
    rw [Finset.sum_apply, sum_restr]
  have hg : ∑ I ∈ auxBoxes P, restr (productBox I) g = g := funext fun x => by
    rw [Finset.sum_apply, sum_restr]
  have h : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, inner ℝ (WithLp.toLp 2 (restr (productBox I) f))
      (blk Z (productBox I) (productBox I') (WithLp.toLp 2 (restr (productBox I') g))) =
        restr (productBox I) f ⬝ᵥ (Z *ᵥ restr (productBox I') g) := fun I _ I' _ =>
    inner_blk Z (fun x h => restr_off x h) (fun x h => restr_off x h)
  rw [sum_congr rfl fun I hI => sum_congr rfl fun I' hI' => h I hI I' hI']
  conv_rhs => rw [← hf, ← hg]
  rw [sum_dotProduct]
  refine sum_congr rfl fun I _ => ?_
  rw [Matrix.mulVec_sum, dotProduct_sum]

/-! ### The expansion about cell means -/

/-- The block term of (6.31) for the boxes `Q`, `Q'` with the values `u`, `u'`. -/
noncomputable def cellTerm (Z : Matrix Λ Λ ℝ) (f : Λ → ℝ) (Q Q' : Finset (Fin 3 → ℤ)) (u u' : ℝ) : ℝ :=
  inner ℝ (WithLp.toLp 2 (cellResidual Q f u)) (blk Z Q Q' (WithLp.toLp 2 (cellResidual Q' f u'))) +
    2 * inner ℝ (WithLp.toLp 2 (cellResidual Q f u)) (blk Z Q Q' (WithLp.toLp 2 (cst Q' (u' - u)))) -
    1 / 2 * inner ℝ (WithLp.toLp 2 (cst Q (u' - u))) (blk Z Q Q' (WithLp.toLp 2 (cst Q' (u' - u))))

lemma cellTerm_eq (Z : Matrix Λ Λ ℝ) (f : Λ → ℝ) (Q Q' : Finset (Fin 3 → ℤ)) (u u' : ℝ) :
    cellTerm Z f Q Q' u u' =
      (∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q', (f x - u) * Z x y * (f y - u')) +
        2 * (∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q', (f x - u) * Z x y * (u' - u)) -
        1 / 2 * ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q', Z x y * (u' - u) ^ 2 := by
  have h3 : ∀ x y : Λ, Z x y * (u' - u) ^ 2 = (u' - u) * Z x y * (u' - u) := fun x y => by ring
  unfold cellTerm
  simp only [h3]
  rw [sum_sum_filter Z Q Q' (fun x => f x - u) (fun y => f y - u'),
    sum_sum_filter Z Q Q' (fun x => f x - u) (fun _ => u' - u),
    sum_sum_filter Z Q Q' (fun _ => u' - u) (fun _ => u' - u),
    inner_blk Z (fun x h => res_off x h) (fun x h => res_off x h),
    inner_blk Z (fun x h => res_off x h) (fun x h => cst_off x h),
    inner_blk Z (fun x h => cst_off x h) (fun x h => cst_off x h)]
  rfl

/-- (6.31) on the boxes of the auxiliary partition. -/
lemma expansion (hcells : QD.M2Cells.Stmt) (hP : IsAuxSidePartitions J a₀ n P) (hJ : 0 < J)
    (Z : Matrix (cube a₀ n) (cube a₀ n) ℝ) (hZt : Zᵀ = Z) (hZ1 : Z *ᵥ (fun _ => 1) = 0)
    (u : (Fin 3 → Finset ℤ) → ℝ) (f : cube a₀ n → ℝ) :
    f ⬝ᵥ (Z *ᵥ f) = ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P,
      cellTerm Z f (productBox I) (productBox I') (u I) (u I') := by
  classical
  have hne : ∀ I ∈ auxBoxes P, (productBox I).Nonempty := fun I hI => by
    have h := box_card_ge hP hJ.le hI
    exact card_pos.1 (by exact_mod_cast (pow_pos hJ 3).trans_le h)
  have hinj : Set.InjOn productBox (auxBoxes P : Set (Fin 3 → Finset ℤ)) := by
    intro I hI I' hI' h
    obtain ⟨x, hx⟩ := hne I hI
    exact box_disjoint hI hI' hx (h ▸ hx)
  have hex : ∃ G : Finpartition (cube a₀ n), G.parts = (auxBoxes P).image productBox := by
    refine ⟨Finpartition.ofExistsUnique ((auxBoxes P).image productBox) ?_ ?_ ?_, rfl⟩
    · intro Q hQ
      obtain ⟨I, hI, rfl⟩ := mem_image.1 hQ
      obtain ⟨lo, hi, -, hbox, hsub, -⟩ := box_data hP hI
      rw [hbox]
      exact hsub
    · intro x hx
      obtain ⟨I, hI, hxI⟩ := exists_auxBox (P := P) ⟨x, hx⟩
      refine ⟨productBox I, ⟨mem_image_of_mem _ hI, hxI⟩, ?_⟩
      rintro Q ⟨hQ, hxQ⟩
      obtain ⟨I', hI', rfl⟩ := mem_image.1 hQ
      rw [box_disjoint hI' hI hxQ hxI]
    · intro h
      obtain ⟨I, hI, h0⟩ := mem_image.1 h
      exact (hne I hI).ne_empty h0
  obtain ⟨G, hG⟩ := hex
  set f₀ : Finset (Fin 3 → ℤ) → ℂ := fun Q =>
    if h : ∃ I ∈ auxBoxes P, productBox I = Q then (u h.choose : ℂ) else 0 with hf₀
  have hf₀I : ∀ I ∈ auxBoxes P, f₀ (productBox I) = (u I : ℂ) := by
    intro I hI
    have h : ∃ I' ∈ auxBoxes P, productBox I' = productBox I := ⟨I, hI, rfl⟩
    simp only [hf₀, dite_eq_left h]
    rw [hinj h.choose_spec.1 hI h.choose_spec.2]
  have hsym : (cplx Z)ᵀ = cplx Z := by rw [← Lib.Cplx.cplx_transpose, hZt]
  have hrow : cplx Z *ᵥ (fun _ => 1) = 0 := by
    have h := Lib.Cplx.cplx_mulVec Z (fun _ => (1 : ℝ))
    rw [Complex.ofReal_one, hZ1] at h
    rw [h]
    funext x
    simp
  have h := hcells n (cube a₀ n) ⟨a₀, rfl⟩ (cplx Z) hsym hrow G f₀ (fun x => (f x : ℂ))
  rw [Lib.Cplx.cplx_form, hG] at h
  simp only [sum_image hinj] at h
  have hentry : ∀ x y, cplx Z x y = (Z x y : ℂ) := fun x y => rfl
  have hpair : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
      ((cellTerm Z f (productBox I) (productBox I') (u I) (u I') : ℝ) : ℂ) =
        (∑ x : cube a₀ n with x.1 ∈ productBox I, ∑ y : cube a₀ n with y.1 ∈ productBox I',
            ((f x : ℂ) - f₀ (productBox I)) * cplx Z x y * ((f y : ℂ) - f₀ (productBox I'))) +
          2 * (∑ x : cube a₀ n with x.1 ∈ productBox I, ∑ y : cube a₀ n with y.1 ∈ productBox I',
            ((f x : ℂ) - f₀ (productBox I)) * cplx Z x y * (f₀ (productBox I') - f₀ (productBox I))) -
          1 / 2 * ∑ x : cube a₀ n with x.1 ∈ productBox I, ∑ y : cube a₀ n with y.1 ∈ productBox I',
            cplx Z x y * (f₀ (productBox I') - f₀ (productBox I)) ^ 2 := by
    intro I hI I' hI'
    rw [cellTerm_eq, hf₀I I hI, hf₀I I' hI']
    simp only [hentry]
    push_cast
    ring
  refine Complex.ofReal_injective (h.trans (Eq.symm ?_))
  rw [Complex.ofReal_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun I hI => ?_
  rw [Complex.ofReal_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun I' hI' => hpair I hI I' hI'

/-! ### Distances between boxes -/

section Side

variable {lo hi : ℤ} (Q : Finpartition (Finset.Icc lo hi)) (hQ : ∀ I ∈ Q.parts, ∃ u v : ℤ, I = Finset.Icc u v)

include hQ in
lemma below_of_rank_lt {I I' : Finset ℤ} (hI : I ∈ Q.parts) (hI' : I' ∈ Q.parts) (h : sideRank Q I < sideRank Q I') :
    ∀ x ∈ I, ∀ y ∈ I', x < y := by
  have hne : I ≠ I' := fun e => h.ne (by rw [e])
  rcases part_tri Q hQ hI hI' hne with h1 | h1
  · exact h1
  · exact absurd (sideRank_lt_of_below Q hI' h1) h.asymm

include hQ in
/-- Between sites of two parts, there are at most `m + 1` parts and at least `m - 1` whole parts, `m` the rank difference. -/
lemma side_dist {I I' : Finset ℤ} (hI : I ∈ Q.parts) (hI' : I' ∈ Q.parts) (hle : sideRank Q I ≤ sideRank Q I')
    {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I') (hxy : x ≤ y) {l L : ℝ} (hl : 0 ≤ l)
    (hsize : ∀ K ∈ Q.parts, l ≤ (K.card : ℝ) ∧ (K.card : ℝ) ≤ L) :
    (y : ℝ) - x + 1 ≤ ((sideRank Q I' : ℝ) - sideRank Q I + 1) * L ∧
      ((sideRank Q I' : ℝ) - sideRank Q I - 1) * l ≤ (y : ℝ) - x + 1 := by
  set r := sideRank Q I with hr
  set r' := sideRank Q I' with hr'
  have hL : 0 ≤ L := hl.trans ((hsize I hI).1.trans (hsize I hI).2)
  have hcardxy : ((Finset.Icc x y).card : ℝ) = (y : ℝ) - x + 1 := by
    have h : ((Finset.Icc x y).card : ℤ) = y - x + 1 := by
      rw [Int.card_Icc]
      omega
    have h' : (((Finset.Icc x y).card : ℤ) : ℝ) = ((y - x + 1 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have hsub : Finset.Icc x y ⊆ Finset.Icc lo hi := by
    intro z hz
    have h1 := mem_Icc.1 (Q.le hI hx)
    have h2 := mem_Icc.1 (Q.le hI' hy)
    rw [mem_Icc] at hz ⊢
    omega
  have hinj : ∀ s : Finset (Finset ℤ), s ⊆ Q.parts → Set.InjOn (sideRank Q) (s : Set (Finset ℤ)) :=
    fun s hs a ha b hb h => sideRank_inj Q hQ (hs ha) (hs hb) h
  constructor
  · set S := Q.parts.filter fun K => r ≤ sideRank Q K ∧ sideRank Q K ≤ r' with hS
    have hSc : S.card ≤ r' - r + 1 := by
      have h1 : S.image (sideRank Q) ⊆ Finset.Icc r r' := fun m hm => by
        obtain ⟨K, hK, rfl⟩ := mem_image.1 hm
        exact mem_Icc.2 (mem_filter.1 hK).2
      have h2 := card_le_card h1
      rw [card_image_of_injOn (hinj S (filter_subset _ _)), Nat.card_Icc] at h2
      omega
    have hcov : Finset.Icc x y ⊆ S.biUnion id := by
      intro z hz
      obtain ⟨K, hK, hzK⟩ := Q.exists_mem (hsub hz)
      rw [mem_Icc] at hz
      refine mem_biUnion.2 ⟨K, mem_filter.2 ⟨hK, ?_, ?_⟩, hzK⟩
      · by_contra hc
        have := below_of_rank_lt Q hQ hK hI (not_le.1 hc) z hzK x hx
        omega
      · by_contra hc
        have := below_of_rank_lt Q hQ hI' hK (not_le.1 hc) y hy z hzK
        omega
    have h1 : ((Finset.Icc x y).card : ℝ) ≤ ∑ K ∈ S, (K.card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ K ∈ S, (K.card : ℝ) ≤ (S.card : ℝ) * L := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun K hK => (hsize K (mem_filter.1 hK).1).2
    have h3 : (S.card : ℝ) ≤ (r' : ℝ) - r + 1 := by
      have : (S.card : ℝ) ≤ ((r' - r + 1 : ℕ) : ℝ) := by exact_mod_cast hSc
      rwa [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this
    rw [← hcardxy]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hL)
  · set S := Q.parts.filter fun K => r < sideRank Q K ∧ sideRank Q K < r' with hS
    have hSc : (r' : ℝ) - r - 1 ≤ S.card := by
      have h1 : Finset.Ioo r r' ⊆ S.image (sideRank Q) := fun m hm => by
        rw [mem_Ioo] at hm
        obtain ⟨K, hK, hKm⟩ := sideRank_surj Q hQ (r := m) (hm.2.trans (sideRank_lt_card Q hI'))
        exact mem_image.2 ⟨K, mem_filter.2 ⟨hK, hKm ▸ hm⟩, hKm⟩
      have h2 := (card_le_card h1).trans card_image_le
      rw [Nat.card_Ioo] at h2
      have h3 : r' ≤ S.card + r + 1 := by omega
      have h4 : (r' : ℝ) ≤ (S.card : ℝ) + r + 1 := by exact_mod_cast h3
      linarith
    have hdis : (S : Set (Finset ℤ)).PairwiseDisjoint id := fun a ha b hb hab =>
      Q.disjoint (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
    have hcov : S.biUnion id ⊆ Finset.Icc x y := by
      intro z hz
      obtain ⟨K, hK, hzK⟩ := mem_biUnion.1 hz
      rw [hS, mem_filter] at hK
      have h1 := below_of_rank_lt Q hQ hI hK.1 hK.2.1 x hx z hzK
      have h2 := below_of_rank_lt Q hQ hK.1 hI' hK.2.2 z hzK y hy
      rw [mem_Icc]
      omega
    have h1 : ∑ K ∈ S, (K.card : ℝ) ≤ ((Finset.Icc x y).card : ℝ) := by
      have h := card_le_card hcov
      rw [card_biUnion hdis] at h
      exact_mod_cast h
    have h2 : (S.card : ℝ) * l ≤ ∑ K ∈ S, (K.card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun K hK => (hsize K (mem_filter.1 hK).1).1
    rw [← hcardxy]
    exact (mul_le_mul_of_nonneg_right hSc hl).trans (h2.trans h1)

include hQ in
/-- The two distance bounds with the absolute rank difference. -/
lemma side_dist_abs {I I' : Finset ℤ} (hI : I ∈ Q.parts) (hI' : I' ∈ Q.parts) {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I')
    {l L : ℝ} (hl : 0 ≤ l) (hsize : ∀ K ∈ Q.parts, l ≤ (K.card : ℝ) ∧ (K.card : ℝ) ≤ L) :
    (((x - y).natAbs : ℕ) : ℝ) + 1 ≤ ((((sideRank Q I' : ℤ) - sideRank Q I).natAbs : ℝ) + 1) * L ∧
      ((((sideRank Q I' : ℤ) - sideRank Q I).natAbs : ℝ) - 1) * l ≤ (((x - y).natAbs : ℕ) : ℝ) + 1 := by
  have key : ∀ (I I' : Finset ℤ), I ∈ Q.parts → I' ∈ Q.parts → sideRank Q I ≤ sideRank Q I' → ∀ x ∈ I, ∀ y ∈ I',
      (((x - y).natAbs : ℕ) : ℝ) + 1 ≤ ((((sideRank Q I' : ℤ) - sideRank Q I).natAbs : ℝ) + 1) * L ∧
      ((((sideRank Q I' : ℤ) - sideRank Q I).natAbs : ℝ) - 1) * l ≤ (((x - y).natAbs : ℕ) : ℝ) + 1 := by
    intro I I' hI hI' hle x hx y hy
    have hm : (((sideRank Q I' : ℤ) - sideRank Q I).natAbs : ℝ) = (sideRank Q I' : ℝ) - sideRank Q I := by
      rw [Nat.cast_natAbs, abs_of_nonneg (by omega)]
      push_cast
      ring
    rcases hle.lt_or_eq with h | h
    · have hxy := below_of_rank_lt Q hQ hI hI' h x hx y hy
      have hd : (((x - y).natAbs : ℕ) : ℝ) = (y : ℝ) - x := by
        rw [Nat.cast_natAbs, abs_of_nonpos (by omega)]
        push_cast
        ring
      rw [hm, hd]
      exact side_dist Q hQ hI hI' hle hx hy hxy.le hl hsize
    · have e : I = I' := sideRank_inj Q hQ hI hI' h
      subst e
      rw [hm, sub_self, zero_add, zero_sub, one_mul]
      refine ⟨?_, le_trans (by linarith) (add_nonneg (Nat.cast_nonneg _) zero_le_one)⟩
      have hu : (((x - y).natAbs : ℕ) : ℝ) + 1 ≤ (I.card : ℝ) := by
        obtain ⟨u, v, -, rfl⟩ := part_form Q hQ hI
        rw [mem_Icc] at hx hy
        have h1 : (x - y).natAbs + 1 ≤ (Finset.Icc u v).card := by
          rw [Int.card_Icc]
          omega
        exact_mod_cast h1
      exact hu.trans (hsize I hI).2
  rcases le_total (sideRank Q I) (sideRank Q I') with h | h
  · exact key I I' hI hI' h x hx y hy
  · have h' := key I' I hI' hI h y hy x hx
    have e1 : (x - y).natAbs = (y - x).natAbs := by omega
    have e2 : ((sideRank Q I' : ℤ) - sideRank Q I).natAbs = ((sideRank Q I : ℤ) - sideRank Q I').natAbs := by omega
    rw [e1, e2]
    exact h'

end Side

/-- Sites of two boxes are at distance at most `(|k| + 1)(2J + 2)`, `k` the offset. -/
lemma supDist_le_offset (hP : IsAuxSidePartitions J a₀ n P) (hJ : 0 ≤ J) {I I' : Fin 3 → Finset ℤ}
    (hI : I ∈ auxBoxes P) (hI' : I' ∈ auxBoxes P) {x y : Fin 3 → ℤ} (hx : x ∈ productBox I)
    (hy : y ∈ productBox I') (k : ℕ) (hk : ∀ i, (brank P I' i - brank P I i).natAbs ≤ k) :
    (supDist x y : ℝ) ≤ (k + 1) * (2 * J + 2) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty (fun i => (x i - y i).natAbs)
  have h := (side_dist_abs (P i) (fun K hK => (hP i K hK).1) (mem_parts hI i) (mem_parts hI' i)
    (Fintype.mem_piFinset.1 hx i) (Fintype.mem_piFinset.1 hy i) hJ fun K hK => (hP i K hK).2).1
  rw [supDist, hi]
  have h2 : (((brank P I' i - brank P I i).natAbs : ℕ) : ℝ) ≤ k := by exact_mod_cast hk i
  have h3 := mul_le_mul_of_nonneg_right (add_le_add h2 (le_refl (1 : ℝ))) (show 0 ≤ 2 * J + 2 by linarith)
  have h4 := h.trans h3
  linarith

/-- Boxes with sites at distance at most `R` have offset at most `(R + 1)/J + 1`. -/
lemma offset_le_of_supDist (hP : IsAuxSidePartitions J a₀ n P) (hJ : 0 < J) {I I' : Fin 3 → Finset ℤ}
    (hI : I ∈ auxBoxes P) (hI' : I' ∈ auxBoxes P) {x y : Fin 3 → ℤ} (hx : x ∈ productBox I)
    (hy : y ∈ productBox I') {R : ℝ} (hR : (supDist x y : ℝ) ≤ R) (i : Fin 3) :
    (((brank P I' i - brank P I i).natAbs : ℕ) : ℝ) ≤ (R + 1) / J + 1 := by
  have h := (side_dist_abs (P i) (fun K hK => (hP i K hK).1) (mem_parts hI i) (mem_parts hI' i)
    (Fintype.mem_piFinset.1 hx i) (Fintype.mem_piFinset.1 hy i) hJ.le fun K hK => (hP i K hK).2).2
  have h1 : (((x i - y i).natAbs : ℕ) : ℝ) ≤ supDist x y := by
    exact_mod_cast le_sup (f := fun i => (x i - y i).natAbs) (mem_univ i)
  have h2 : (((brank P I' i - brank P I i).natAbs : ℝ) - 1) ≤ (R + 1) / J := by
    rw [le_div_iff₀ hJ]
    exact h.trans (by linarith)
  linarith

end QD.M9Symmetric
