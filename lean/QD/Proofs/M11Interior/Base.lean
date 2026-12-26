module

public import QD.Proofs.M11Interior.Calculus
public import QD.Lib.SlidingAverage
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Defs.M1.Matrices
public import QD.Defs.M2.Localization
public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Lib.SiteBounds
public import QD.Lib.Approx

/-!
# Lemma 16.7: the basic matrices on a cube and on a smaller cube

The walk, the sliding average and the two-resolvent matrix of the large cube agree, near a point far inside the smaller cube,
with those of the smaller cube.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

variable {Λ Λ' : Finset Site} {M : ℕ}

/-- The smaller cube contains every site of the large cube within distance `R` of `c`. -/
def Deep (c : Site) (Λ Λ' : Finset Site) (R : ℝ) : Prop :=
  ∀ y ∈ Λ, (supDist c y : ℝ) ≤ R → y ∈ Λ'

/-- The geometry of a pair of cubes with a centre. -/
noncomputable def siteGeo (h : Λ' ⊆ Λ) (c : Site) : Geo Λ Λ' where
  ι x := ⟨x.1, h x.2⟩
  d a a' := supDist a.1 a'.1
  ρ a := supDist c a.1
  inj x y e := Subtype.ext (congrArg (fun z : Λ => z.1) e)
  d_nonneg _ _ := Nat.cast_nonneg _
  lip a a' := by
    have h1 := QD.Lib.Walk.supDist_triangle c a'.1 a.1
    have h2 := QD.Lib.Walk.supDist_triangle c a.1 a'.1
    rw [QD.Lib.SupDist.supDist_comm a'.1] at h1
    have h1' : (supDist c a.1 : ℝ) ≤ supDist c a'.1 + supDist a.1 a'.1 := by exact_mod_cast h1
    have h2' : (supDist c a'.1 : ℝ) ≤ supDist c a.1 + supDist a.1 a'.1 := by exact_mod_cast h2
    rw [abs_sub_le_iff]
    constructor <;> linarith

/-- A site within distance `k` of a site near the centre belongs to the smaller cube. -/
lemma Deep.mem {c x y : Site} {R r k : ℝ} (h : Deep c Λ Λ' R) (hx : (supDist c x : ℝ) ≤ r)
    (hxy : (supDist x y : ℝ) ≤ k) (hR : r + k ≤ R) (hy : y ∈ Λ) : y ∈ Λ' := by
  refine h y hy ?_
  have h1 : (supDist c y : ℝ) ≤ supDist c x + supDist x y := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle c x y
  linarith

/-! ### The walk -/

lemma walk_nice (cf : Cond) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (Λ : Finset Site) :
    Nice (fun a a' : Λ => (supDist a.1 a'.1 : ℝ)) (cplx (walkMatrix cf Λ)) 1 1 := by
  have hn : ∀ x y : Λ, ‖cplx (walkMatrix cf Λ) x y‖ = walkMatrix cf Λ x y := fun x y => by
    rw [cplx, Matrix.map_apply, Complex.norm_real,
      Real.norm_of_nonneg (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)]
  have hd : ∀ x y : Λ, ‖cplx (walkMatrix cf Λ) x y‖ * (supDist x.1 y.1 : ℝ) ≤ walkMatrix cf Λ x y := by
    intro x y
    rw [hn]
    by_cases h0 : walkMatrix cf Λ x y = 0
    · rw [h0, zero_mul]
    have h1 : (supDist x.1 y.1 : ℝ) ≤ 1 := by
      exact_mod_cast QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y h0
    exact (mul_le_mul_of_nonneg_left h1 (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)).trans_eq (mul_one _)
  refine ⟨QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm
    (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum, ?_⟩
  refine norm_comm_le _ zero_le_one (fun x => ?_) fun y => ?_
  · exact (Finset.sum_le_sum fun y _ => hd x y).trans_eq (QD.Lib.Walk.walkMatrix_row_sum x)
  · refine (Finset.sum_le_sum fun x _ => hd x y).trans_eq ?_
    rw [Finset.sum_congr rfl fun x _ => QD.Lib.Walk.walkMatrix_symm x y]
    exact QD.Lib.Walk.walkMatrix_row_sum y

lemma walk_half (cf : Cond) (h : Λ' ⊆ Λ) (c : Site) {R0 R : ℝ} (hdeep : Deep c Λ Λ' R) (hR : R0 + 1 ≤ R) :
    Half (siteGeo h c).ι (siteGeo h c).ρ (cplx (walkMatrix cf Λ)) (cplx (walkMatrix cf Λ')) R0 0 := by
  refine Half.of_eq (siteGeo h c).inj fun b hb => ?_
  change (supDist c b.1 : ℝ) ≤ R0 at hb
  have hbond : ∀ y : Λ, y.1 ≠ b.1 → cf.bond b.1 y.1 ≠ 0 → y.1 ∈ Λ' := by
    intro y hy hne
    have hby : (⟨b.1, h b.2⟩ : Λ) ≠ y := fun e => hy (congrArg (fun z : Λ => z.1) e).symm
    have h1 : walkMatrix cf Λ ⟨b.1, h b.2⟩ y = cf.bond b.1 y.1 := ite_eq_right hby
    have h2 := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero (cf := cf) _ y (h1 ▸ hne)
    exact hdeep.mem hb (k := 1) (by exact_mod_cast h2) hR y.2
  constructor
  · intro b'
    have e : walkMatrix cf Λ ((siteGeo h c).ι b') ((siteGeo h c).ι b) = walkMatrix cf Λ' b' b := by
      unfold walkMatrix
      by_cases hbb : b' = b
      · subst hbb
        rw [ite_eq_left rfl, ite_eq_left rfl]
        congr 1
        refine (Finset.sum_subset (Finset.erase_subset_erase _ h) fun y hy hy' => ?_).symm
        rw [Finset.mem_erase] at hy hy'
        by_contra hne
        exact hy' ⟨hy.1, hbond ⟨y, hy.2⟩ hy.1 hne⟩
      · rw [ite_eq_right hbb, ite_eq_right fun e => hbb ((siteGeo h c).inj e)]
        rfl
    simp only [cplx, Matrix.map_apply, e]
  · intro a ha
    have h0 : walkMatrix cf Λ a ((siteGeo h c).ι b) = 0 := by
      by_contra h0
      have h1 := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero (cf := cf) a _ h0
      change supDist a.1 b.1 ≤ 1 at h1
      rw [QD.Lib.SupDist.supDist_comm] at h1
      have h2 : a.1 ∈ Λ' := hdeep.mem hb (k := 1) (by exact_mod_cast h1) hR a.2
      exact ha ⟨a.1, h2⟩ (Subtype.ext rfl)
    simp only [cplx, Matrix.map_apply, h0, Complex.ofReal_zero]

lemma walk_transpose (cf : Cond) (Λ : Finset Site) : (cplx (walkMatrix cf Λ))ᵀ = cplx (walkMatrix cf Λ) := by
  ext x y
  simp only [Matrix.transpose_apply, cplx, Matrix.map_apply, QD.Lib.Walk.walkMatrix_symm (x := y) (y := x)]

lemma loc_walk (cf : Cond) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (h : Λ' ⊆ Λ) (c : Site)
    {R0 R : ℝ} (hdeep : Deep c Λ Λ' R) (hR : R0 + 1 ≤ R) :
    Loc (siteGeo h c) (cplx (walkMatrix cf Λ)) (cplx (walkMatrix cf Λ')) R0 1 1 0 :=
  ⟨walk_nice cf hc hdeg Λ, walk_nice cf hc hdeg Λ', walk_half cf h c hdeep hR, by
    rw [walk_transpose, walk_transpose]
    exact walk_half cf h c hdeep hR⟩

/-! ### The sliding average -/

lemma norm_slidingAverage_apply (Λ : Finset Site) (ℓ : ℕ) (x y : Λ) :
    ‖slidingAverage Λ ℓ x y‖ = QD.Lib.SlidingAverage.avgReal Λ ℓ x y := by
  rw [QD.Lib.SlidingAverage.slidingAverage_apply, Complex.norm_real,
    Real.norm_of_nonneg (QD.Lib.SlidingAverage.avgReal_nonneg x y)]

lemma slidingAverage_nice (a : Site) {ℓ n : ℕ} (hℓ : ℓ + 1 ≤ n) :
    Nice (fun x x' : cube a n => (supDist x.1 x'.1 : ℝ)) (slidingAverage (cube a n) ℓ) 8 (8 * ℓ) := by
  have hrow : ∀ x : cube a n, ∑ y, ‖slidingAverage (cube a n) ℓ x y‖ ≤ 8 := fun x => by
    rw [Finset.sum_congr rfl fun y _ => norm_slidingAverage_apply _ _ x y,
      QD.Lib.SlidingAverage.avgReal_row_sum]
    norm_num
  have hcol : ∀ y : cube a n, ∑ x, ‖slidingAverage (cube a n) ℓ x y‖ ≤ 8 := fun y => by
    rw [Finset.sum_congr rfl fun x _ => norm_slidingAverage_apply _ _ x y]
    exact QD.Lib.SlidingAverage.sum_avgReal_col_le_eight hℓ y
  have hd : ∀ x y : cube a n, ‖slidingAverage (cube a n) ℓ x y‖ * (supDist x.1 y.1 : ℝ) ≤
      (ℓ : ℝ) * ‖slidingAverage (cube a n) ℓ x y‖ := by
    intro x y
    rw [norm_slidingAverage_apply, mul_comm (ℓ : ℝ)]
    by_cases h0 : QD.Lib.SlidingAverage.avgReal (cube a n) ℓ x y = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (QD.Lib.SlidingAverage.avgReal_nonneg x y)
    exact_mod_cast QD.Lib.SlidingAverage.supDist_le_of_avgReal_ne_zero h0
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  refine ⟨QD.Lib.Schur.norm_le_of_row_col_sum _ (by norm_num) hrow hcol, ?_⟩
  refine norm_comm_le _ (mul_nonneg (by norm_num) hℓ0) (fun x => ?_) fun y => ?_
  · refine (Finset.sum_le_sum fun y _ => hd x y).trans ?_
    rw [← Finset.mul_sum, mul_comm 8]
    exact mul_le_mul_of_nonneg_left (hrow x) hℓ0
  · refine (Finset.sum_le_sum fun x _ => hd x y).trans ?_
    rw [← Finset.mul_sum, mul_comm 8]
    exact mul_le_mul_of_nonneg_left (hcol y) hℓ0

/-- The neighbourhood of a site near the centre is the same in the two cubes. -/
lemma nbhd_eq {c x : Site} {R r : ℝ} {ℓ : ℕ} (h : Λ' ⊆ Λ) (hdeep : Deep c Λ Λ' R) (hx : (supDist c x : ℝ) ≤ r)
    (hR : r + ℓ ≤ R) : Λ.filter (fun y => supDist y x ≤ ℓ) = Λ'.filter fun y => supDist y x ≤ ℓ := by
  ext y
  simp only [Finset.mem_filter]
  refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨h hy.1, hy.2⟩⟩
  refine hdeep.mem hx (k := ℓ) ?_ hR hy.1
  rw [QD.Lib.SupDist.supDist_comm]
  exact_mod_cast hy.2

lemma sliding_entry {ℓ : ℕ} {x y : Λ'} {X Y : Λ} (hx : X.1 = x.1) (hy : Y.1 = y.1)
    (hnb : Λ.filter (fun z => supDist z x.1 ≤ ℓ) = Λ'.filter fun z => supDist z x.1 ≤ ℓ) :
    slidingAverage Λ ℓ X Y = slidingAverage Λ' ℓ x y := by
  unfold slidingAverage
  rw [hx, hy, hnb]

lemma sliding_zero {ℓ : ℕ} {X Y : Λ} (h : ¬ supDist Y.1 X.1 ≤ ℓ) : slidingAverage Λ ℓ X Y = 0 :=
  ite_eq_right h

lemma loc_sliding (a a' : Site) {ℓ n n' : ℕ} (hℓ : ℓ + 1 ≤ n) (hℓ' : ℓ + 1 ≤ n') (h : cube a' n' ⊆ cube a n)
    (c : Site) {R0 R : ℝ} (hdeep : Deep c (cube a n) (cube a' n') R) (hR : R0 + ℓ + ℓ ≤ R) :
    Loc (siteGeo h c) (slidingAverage (cube a n) ℓ) (slidingAverage (cube a' n') ℓ) R0 8 (8 * ℓ) 0 := by
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hι : ∀ x, ((siteGeo h c).ι x).1 = x.1 := fun _ => rfl
  refine ⟨slidingAverage_nice a hℓ, slidingAverage_nice a' hℓ', ?_, ?_⟩
  · refine Half.of_eq (siteGeo h c).inj fun b hb => ?_
    replace hb : (supDist c b.1 : ℝ) ≤ R0 := hb
    constructor
    · intro b'
      by_cases hd : supDist b.1 b'.1 ≤ ℓ
      swap
      · rw [sliding_zero (by rwa [hι, hι]), sliding_zero hd]
      have hb' : (supDist c b'.1 : ℝ) ≤ R0 + ℓ := by
        have h1 : (supDist c b'.1 : ℝ) ≤ supDist c b.1 + supDist b.1 b'.1 := by
          exact_mod_cast QD.Lib.Walk.supDist_triangle c b.1 b'.1
        have h2 : (supDist b.1 b'.1 : ℝ) ≤ ℓ := by exact_mod_cast hd
        linarith
      exact sliding_entry (hι _) (hι _) (nbhd_eq h hdeep hb' hR)
    · intro x hx
      refine sliding_zero fun hd => ?_
      rw [hι] at hd
      have h1 : x.1 ∈ cube a' n' := hdeep.mem hb (k := ℓ) (by exact_mod_cast hd) (by linarith) x.2
      exact hx ⟨x.1, h1⟩ (Subtype.ext rfl)
  · refine Half.of_eq (siteGeo h c).inj fun b hb => ?_
    replace hb : (supDist c b.1 : ℝ) ≤ R0 := hb
    constructor
    · intro b'
      rw [Matrix.transpose_apply, Matrix.transpose_apply]
      exact sliding_entry (hι _) (hι _) (nbhd_eq h hdeep hb (by linarith))
    · intro x hx
      rw [Matrix.transpose_apply]
      refine sliding_zero fun hd => ?_
      rw [hι, QD.Lib.SupDist.supDist_comm] at hd
      have h1 : x.1 ∈ cube a' n' := hdeep.mem hb (k := ℓ) (by exact_mod_cast hd) (by linarith) x.2
      exact hx ⟨x.1, h1⟩ (Subtype.ext rfl)

/-! ### The two-resolvent matrix -/

lemma comm_twoRes (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (φ : Λ → ℝ) :
    comm φ (twoRes Z Zᴴ) = twoRes (comm (fun p => φ p.1) Z) Zᴴ := by
  ext x y
  rw [comm_apply]
  unfold twoRes
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm_apply, mul_assoc]

/-- The norm and the commutators of `𝒳(G, G^*)` from those of `G`. -/
lemma twoRes_nice (hM : 1 ≤ M) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {K g m : ℝ} (hZ : ‖Z‖ ≤ g)
    (hK : ‖twoRes Z Zᴴ‖ ≤ K)
    (hc : Nice (fun p q : Λ × Fin M => (supDist p.1.1 q.1.1 : ℝ)) Z g m) :
    Nice (fun a a' : Λ => (supDist a.1 a'.1 : ℝ)) (twoRes Z Zᴴ) K (m * g) := by
  refine ⟨hK, fun φ hφ => ?_⟩
  rw [comm_twoRes]
  have h1 := hc.2 (fun p => φ p.1) fun p q => hφ _ _
  have hg : ‖Zᴴ‖ ≤ g := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans
    (mul_le_mul h1 hg (norm_nonneg _) ((norm_nonneg _).trans h1))

lemma norm_twoRes_entry_le (hM : 1 ≤ M) (P Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) {p q : ℝ}
    (hp : 0 ≤ p) (hP : ∀ i j, ‖P (x, i) (y, j)‖ ≤ p) (hQ : ∀ i j, ‖Q (y, j) (x, i)‖ ≤ q) :
    ‖twoRes P Q x y‖ ≤ M * (p * q) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  unfold twoRes
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hM0]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul (hP i j) (hQ i j) (norm_nonneg _) hp))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma twoRes_sub_entry (P Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes P Pᴴ x y - twoRes Q Qᴴ x y = twoRes (P - Q) Pᴴ x y + twoRes Q (P - Q)ᴴ x y := by
  unfold twoRes
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_sub, Matrix.sub_apply, Matrix.sub_apply]
  ring

/-- The difference of the two-resolvent matrices at a pair whose blocks of the two resolvents are close. -/
lemma norm_twoRes_sub_le (hM : 1 ≤ M) (P Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) {η g : ℝ}
    (hP : ‖P‖ ≤ g) (hQ : ∀ p q, ‖Q p q‖ ≤ g) (hΔ : ∀ i j, ‖(P - Q) (x, i) (y, j)‖ ≤ η) (hη : 0 ≤ η) :
    ‖twoRes P Pᴴ x y - twoRes Q Qᴴ x y‖ ≤ M * (η * g) + M * (g * η) := by
  have hg : 0 ≤ g := (norm_nonneg _).trans hP
  have he : ∀ (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q, ‖Aᴴ q p‖ = ‖A p q‖ := fun A p q => by
    rw [Matrix.conjTranspose_apply, norm_star]
  rw [twoRes_sub_entry]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_twoRes_entry_le hM _ _ x y hη hΔ fun i j => ?_
    rw [he]
    exact (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans hP
  · refine norm_twoRes_entry_le hM _ _ x y hg (fun i j => hQ _ _) fun i j => ?_
    rw [he]
    exact hΔ i j

/-- The two-resolvent matrices of the two cubes agree near the centre if the rows and columns of the resolvents do. -/
lemma twoRes_half (hM : 1 ≤ M) (h : Λ' ⊆ Λ) (c : Site) {R0 η g : ℝ} (hη : 0 ≤ η) (hg : 0 ≤ g)
    (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (G₂ : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (hG₁ : ‖G₁‖ ≤ g)
    (hE : ∀ p q, ‖(extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ≤ g)
    (hrow : ∀ b : Λ', (supDist c b.1 : ℝ) ≤ R0 → ∀ (a : Λ) i j,
      ‖(G₁ - (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ((siteGeo h c).ι b, i) (a, j)‖ ≤ η)
    (hcol : ∀ b : Λ', (supDist c b.1 : ℝ) ≤ R0 → ∀ (a : Λ) i j,
      ‖(G₁ - (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (a, i) ((siteGeo h c).ι b, j)‖ ≤ η) :
    let e := (Fintype.card Λ : ℝ) * (Fintype.card Λ' : ℝ) * (M * (η * g) + M * (g * η))
    Half (siteGeo h c).ι (siteGeo h c).ρ (twoRes G₁ G₁ᴴ) (twoRes G₂ G₂ᴴ) R0 e ∧
      Half (siteGeo h c).ι (siteGeo h c).ρ (twoRes G₁ G₁ᴴ)ᵀ (twoRes G₂ G₂ᴴ)ᵀ R0 e := by
  intro e
  have hext : ∀ (a' b' : Λ') i j,
      (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ((siteGeo h c).ι a', i) ((siteGeo h c).ι b', j) =
        G₂ (a', i) (b', j) := by
    intro a' b' i j
    exact dite_eq_left (And.intro a'.2 b'.2)
  have hout : ∀ (a b : Λ) i j, a.1 ∉ Λ' ∨ b.1 ∉ Λ' →
      (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a, i) (b, j) = 0 := by
    intro a b i j hab
    exact dite_eq_right fun h' => hab.elim (fun h1 => h1 h'.1) fun h1 => h1 h'.2
  have h1 : ∀ (a : Λ) (b : Λ'), (extMat (siteGeo h c).ι * twoRes G₂ G₂ᴴ) a b =
      twoRes (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (extendByZero G₂)ᴴ a ((siteGeo h c).ι b) := by
    intro a b
    by_cases ha : ∃ a', (siteGeo h c).ι a' = a
    · obtain ⟨a', rfl⟩ := ha
      rw [extMat_mul_apply (siteGeo h c).inj]
      unfold twoRes
      simp only [Matrix.conjTranspose_apply, hext]
    · push Not at ha
      have ha' : a.1 ∉ Λ' := fun hm => ha ⟨a.1, hm⟩ (Subtype.ext rfl)
      rw [extMat_mul_of_notMem _ ha]
      unfold twoRes
      simp only [hout a _ _ _ (Or.inl ha'), zero_mul, Finset.sum_const_zero, mul_zero]
  have h2 : ∀ (a : Λ) (b : Λ'), (extMat (siteGeo h c).ι * (twoRes G₂ G₂ᴴ)ᵀ) a b =
      twoRes (extendByZero G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (extendByZero G₂)ᴴ ((siteGeo h c).ι b) a := by
    intro a b
    by_cases ha : ∃ a', (siteGeo h c).ι a' = a
    · obtain ⟨a', rfl⟩ := ha
      rw [extMat_mul_apply (siteGeo h c).inj, Matrix.transpose_apply]
      unfold twoRes
      simp only [Matrix.conjTranspose_apply, hext]
    · push Not at ha
      have ha' : a.1 ∉ Λ' := fun hm => ha ⟨a.1, hm⟩ (Subtype.ext rfl)
      rw [extMat_mul_of_notMem _ ha]
      unfold twoRes
      simp only [hout _ a _ _ (Or.inr ha'), zero_mul, Finset.sum_const_zero, mul_zero]
  have he0 : 0 ≤ M * (η * g) + M * (g * η) := by positivity
  constructor
  · refine Half.of_entries he0 fun b hb a => ?_
    rw [Matrix.sub_apply, mul_extMat, h1]
    exact norm_twoRes_sub_le hM _ _ _ _ hG₁ hE (fun i j => hcol b hb a i j) hη
  · refine Half.of_entries he0 fun b hb a => ?_
    rw [Matrix.sub_apply, mul_extMat, h2, Matrix.transpose_apply]
    exact norm_twoRes_sub_le hM _ _ _ _ hG₁ hE (fun i j => hrow b hb a i j) hη

/-! ### The commutators of the resolvent -/

/-- The commutators of a range-one input with the Lipschitz functions of the sites. -/
lemma rangeOne_nice {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hr : IsRangeOne H) {J : ℝ} (hH : ‖H‖ ≤ J) :
    ∀ φ : Λ × Fin M → ℝ, (∀ p q, |φ p - φ q| ≤ (supDist p.1.1 q.1.1 : ℝ)) → ‖comm φ H‖ ≤ 27 * M * J := by
  intro φ hφ
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans hH
  have hent : ∀ p q : Λ × Fin M, ‖H p q‖ * (supDist p.1.1 q.1.1 : ℝ) ≤
      if supDist p.1.1 q.1.1 ≤ 1 then J else 0 := by
    intro p q
    split_ifs with h
    · have h1 : (supDist p.1.1 q.1.1 : ℝ) ≤ 1 := by exact_mod_cast h
      exact (mul_le_mul ((QD.Lib.Walk.norm_entry_le_norm H p q).trans hH) h1 (Nat.cast_nonneg _) hJ0).trans_eq
        (mul_one J)
    · have h0 : H p q = 0 := by
        have hne : p.1 ≠ q.1 := fun e => h (by rw [e, QD.Lib.Walk.supDist_self]; exact zero_le_one)
        have hnn : ¬ IsNNBond p.1.1 q.1.1 := by
          intro hb
          refine h (Finset.sup_le fun i _ => ?_)
          have hb' : ∑ i, (p.1.1 i - q.1.1 i).natAbs = 1 := hb
          exact hb' ▸ Finset.single_le_sum (f := fun i => (p.1.1 i - q.1.1 i).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        exact congrFun (congrFun (hr p.1 q.1 hne hnn) p.2) q.2
      rw [h0, norm_zero, zero_mul]
  have hsum : ∀ x : Λ, ∑ q : Λ × Fin M, (if supDist x.1 q.1.1 ≤ 1 then J else 0) ≤ 27 * M * J := by
    intro x
    have e : ∑ q : Λ × Fin M, (if supDist x.1 q.1.1 ≤ 1 then J else 0) =
        M * (((Finset.univ.filter fun y : Λ => supDist x.1 y.1 ≤ 1).card : ℝ) * J) := by
      rw [Fintype.sum_prod_type_right]
      have e1 : ∑ y : Λ, (if supDist x.1 y.1 ≤ 1 then J else 0) =
          ((Finset.univ.filter fun y : Λ => supDist x.1 y.1 ≤ 1).card : ℝ) * J := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun (_ : Fin M) _ => e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h27 : ((Finset.univ.filter fun y : Λ => supDist x.1 y.1 ≤ 1).card : ℝ) ≤ 27 := by
      exact_mod_cast QD.Lib.SiteBounds.card_supDist_le_one x
    rw [e]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h27 hJ0) (Nat.cast_nonneg M)).trans_eq ?_
    ring
  refine norm_comm_le (d := fun p q : Λ × Fin M => (supDist p.1.1 q.1.1 : ℝ)) H
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hJ0) (fun p => ?_) (fun q => ?_) φ hφ
  · exact (Finset.sum_le_sum fun q _ => hent p q).trans (hsum p.1)
  · refine (Finset.sum_le_sum fun p _ => (hent p q).trans_eq ?_).trans (hsum q.1)
    rw [QD.Lib.SupDist.supDist_comm]

/-- The commutators of the shifted resolvent. -/
lemma resolvent_nice {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hsolv : SolvesShifted H S s z g) (hr : IsRangeOne H) (hJ : 1000 ≤ J) (hMJ : (M : ℝ) ≤ J) (hH : ‖H‖ ≤ J)
    (hG : ‖shiftedResolvent H S s z g‖ ≤ J ^ 10) :
    Nice (fun p q : Λ × Fin M => (supDist p.1.1 q.1.1 : ℝ)) (shiftedResolvent H S s z g) (J ^ 10) (J ^ 23) := by
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hA : Nice (fun p q : Λ × Fin M => (supDist p.1.1 q.1.1 : ℝ)) (shiftedArg H S s z g)
      ‖shiftedArg H S s z g‖ (27 * M * J) := by
    refine ⟨le_rfl, fun φ hφ => ?_⟩
    have e : comm φ (shiftedArg H S s z g) = comm φ H := by
      have h0 : ∀ u : Λ × Fin M → ℂ, comm φ (Matrix.diagonal u) = 0 := fun u => by
        rw [comm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
        congr 1
        funext c
        ring
      have hsub : ∀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, comm φ (A - B) = comm φ A - comm φ B := fun A B => by
        unfold comm
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      have hsm : ∀ (c : ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), comm φ (c • A) = c • comm φ A := fun c A => by
        unfold comm
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      unfold shiftedArg orbDiag
      rw [hsub, hsub, hsm, hsm, h0, ← Matrix.diagonal_one, h0, smul_zero, smul_zero, sub_zero, sub_zero]
    rw [e]
    exact rangeOne_nice hr hH φ hφ
  have h := hA.inv (a := J ^ 10) hsolv.1 hG fun _ _ => Nat.cast_nonneg _
  refine ⟨h.1, fun φ hφ => (h.2 φ hφ).trans ?_⟩
  have h27 : 27 * (M : ℝ) * J ≤ J ^ 3 := by
    have e : J ^ 3 = J * J * J := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hMJ (Nat.cast_nonneg _) hJ0) hJ0
  refine (mul_le_mul_of_nonneg_left h27 (by positivity)).trans_eq ?_
  rw [← pow_mul, ← pow_add]

end QD.M11Interior
