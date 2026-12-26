module

public import QD.Proofs.M9Realrelative.Disp
public import QD.Statements.M1.M1Walk
public import QD.Statements.M9.M9Symmetric
public import QD.Defs.M9.Event
public import QD.Lib.Walk
public import QD.Lib.Cplx
public import QD.Lib.RelNorm
public import QD.Lib.BranchRegularity.LeftLimit
public import QD.Lib.BranchRegularity.PathRight

/-!
# Lemma 14.22, Step 2: the symmetric real error

The symmetric part of `𝒞⁰ - 𝒰⁰` satisfies (14.37) and has decaying blocks, so
Lemma 14.14 applies to it. The block decay follows from the displacement estimates of `X⁺` and of the walk.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {J b β : ℝ} {Z : Matrix Λ Λ ℂ}

/-! ### Displacements of the factors -/

/-- A matrix which vanishes between cells of coordinate diameter `≤ J` about representatives has bounded displacements. -/
lemma DB_cells (hJ : 0 < J) (f : Λ → Λ) (hf : ∀ (x : Λ) i, |((x.1 i - (f x).1 i : ℤ) : ℝ)| ≤ J)
    (hZ : ∀ x y, f x ≠ f y → Z x y = 0) : DB J (2 ^ 200 * ‖Z‖) Z := fun i k hk => by
  set u : Λ → ℝ := fun x => du J i x (f x) with hu
  have hu1 : ∀ x, |u x| ≤ 1 := fun x => by
    rw [hu]
    change |((x.1 i - (f x).1 i : ℤ) : ℝ) / J| ≤ 1
    rw [abs_div, abs_of_pos hJ, div_le_one hJ]
    exact hf x i
  have hd : ∀ (v : Λ → ℝ) (j : ℕ), (∀ x, |v x| ≤ 1) → ‖diagonal fun x => (v x : ℂ) ^ j‖ ≤ 1 := fun v j hv => by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hv x)
  have e : disp J i k Z = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) •
      ((diagonal fun x => (u x : ℂ) ^ j) * Z * diagonal fun x => ((-u x : ℝ) : ℂ) ^ (k - j)) := by
    ext x y
    simp only [disp, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul]
    by_cases h : f x = f y
    swap
    · rw [hZ x y h]
      simp
    have e1 : (du J i x y : ℂ) = (u x : ℂ) + ((-u y : ℝ) : ℂ) := by
      have h1 : du J i x y = u x + -u y := by
        simp only [hu, du, h]
        push_cast
        ring
      rw [h1, Complex.ofReal_add]
    rw [e1, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.range (k + 1), ‖(k.choose j : ℂ) •
      ((diagonal fun x => (u x : ℂ) ^ j) * Z * diagonal fun x => ((-u x : ℝ) : ℂ) ^ (k - j))‖ ≤
      (k.choose j : ℝ) * ‖Z‖ := fun j _ => by
    rw [norm_smul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul (norm_mul_le _ _) (hd (fun x => -u x) _ fun x => by rw [abs_neg]; exact hu1 x)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd u j hu1)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_choose_le hk) (norm_nonneg _)

/-- A substochastic nearest-neighbour matrix has bounded displacements. -/
lemma DB_walk (hJ : 1 ≤ J) {S : Matrix Λ Λ ℝ} (hnn : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hr : ∀ x y : Λ, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) : DB J 1 (cplx S) := fun i k _ => by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h : ∀ x y, ‖disp J i k (cplx S) x y‖ ≤ S x y := fun x y => by
    rcases eq_or_ne (S x y) 0 with h0 | h0
    · simp [disp, cplx, h0]
    have h1 : |du J i x y| ≤ 1 := by
      have h2 : (x.1 i - y.1 i).natAbs ≤ 1 :=
        (Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)).trans (hr x y h0)
      have h3 : |((x.1 i - y.1 i : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le, Int.abs_eq_natAbs]
        exact_mod_cast h2
      rw [du, abs_div, abs_of_pos hJ0, div_le_one hJ0]
      exact h3.trans hJ
    rw [disp, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, cplx, map_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (hnn x y)]
    exact mul_le_of_le_one_left (hnn x y) (pow_le_one₀ (abs_nonneg _) h1)
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ zero_le_one (fun x => ?_) fun y => ?_
  · exact (Finset.sum_le_sum fun y _ => h x y).trans_eq (hrow x)
  · refine (Finset.sum_le_sum fun x _ => h x y).trans_eq ?_
    simp_rw [hsymm _ y]
    exact hrow y

/-- A matrix with bounded moments of its rows and columns has bounded displacements. -/
lemma DB_moments (hJ : 0 < J) (hb : 0 ≤ b)
    (hrow : ∀ k ≤ 200, ∀ x : Λ, ∑ y, ((supDist x.1 y.1 : ℝ) / J) ^ k * ‖Z x y‖ ≤ b)
    (hcol : ∀ k ≤ 200, ∀ y : Λ, ∑ x, ((supDist x.1 y.1 : ℝ) / J) ^ k * ‖Z x y‖ ≤ b) : DB J b Z := fun i k hk => by
  have h : ∀ x y, ‖disp J i k Z x y‖ ≤ ((supDist x.1 y.1 : ℝ) / J) ^ k * ‖Z x y‖ := fun x y => by
    have h1 : |du J i x y| ≤ (supDist x.1 y.1 : ℝ) / J := by
      rw [du, abs_div, abs_of_pos hJ]
      refine div_le_div_of_nonneg_right ?_ hJ.le
      have h2 : (x.1 i - y.1 i).natAbs ≤ supDist x.1 y.1 :=
        Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)
      rw [← Int.cast_abs, ← Int.cast_natCast (supDist x.1 y.1), Int.cast_le, Int.abs_eq_natAbs]
      exact_mod_cast h2
    rw [disp, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 _) (norm_nonneg _)
  exact QD.Lib.Schur.norm_le_of_row_col_sum _ hb (fun x => (Finset.sum_le_sum fun y _ => h x y).trans (hrow k hk x))
    fun y => (Finset.sum_le_sum fun x _ => h x y).trans (hcol k hk y)

/-! ### The walk kernel at a real energy and the reference resolvent -/

/-- The bounded displacements of `(1 - s) K_s(E+i0, E-i0)`, uniformly in the cube, from Lemma 5.5. -/
lemma exists_DB_kernel (hwalk : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {Eb : ℝ}
    (hE0 : 0 ≤ Eb) (hE2 : Eb < 2) :
    ∃ bK : ℝ, 0 ≤ bK ∧ ∀ (a₀ : Fin 3 → ℤ) (n : ℕ) (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ E : ℝ, |E| ≤ Eb → ∀ s J : ℝ, 0 ≤ s → s < 1 → 1 ≤ J → J ≤ heightLength (1 - s) 0 →
        heightLength (1 - s) 0 ≤ 2 * J → 2 * J ≤ n →
        DB J bK (((1 - s : ℝ) : ℂ) • walkKernel (walkMatrix c (cube a₀ n)) s (mscBoundary E) (conj (mscBoundary E))) := by
  obtain ⟨C, c₁, -, -, Cm, h⟩ := hwalk cstar hc0 hc1 (-Eb) Eb (by linarith) (by linarith) hE2 1 le_rfl 1 one_pos
  refine ⟨∑ k ∈ Finset.range 201, 2 ^ k * |Cm k|, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro a₀ n cf hc hdeg E hE s J hs0 hs1 hJ hJh hh2 hJn
  have hn : 1 ≤ n := by
    have h2 : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  have hside : ∀ i, boxSide (fun i => a₀ i + 1) (fun i => a₀ i + n) i = n := fun i => by
    change a₀ i + n - (a₀ i + 1) + 1 = n
    ring
  have hlohi : (fun i => a₀ i + 1) ≤ (fun i => a₀ i + (n : ℤ)) := fun i => by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    change a₀ i + 1 ≤ a₀ i + n
    omega
  obtain ⟨-, -, -, -, hres⟩ := h (cube a₀ n) _ _ n hlohi rfl (fun i => (hside i).le)
    (fun i => by rw [hside i, one_mul, Int.cast_natCast]) cf hc hdeg
  have hEm := abs_le.1 hE
  have h' := hres E E 0 ⟨hEm.1, hEm.2⟩ ⟨hEm.1, hEm.2⟩ le_rfl zero_le_one true false s hs0 hs1.le (by linarith)
  have hτ : 0 < 1 - s := by linarith
  dsimp only at h'
  rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right (lt_irrefl (0 : ℝ))] at h'
  simp only [↓reduceIte, Bool.false_eq_true] at h'
  obtain ⟨-, -, -, hmom⟩ := h' (by rw [one_mul]; exact hh2.trans hJn)
  set K := walkKernel (walkMatrix cf (cube a₀ n)) s (mscBoundary E) (conj (mscBoundary E)) with hK
  set H := heightLength (1 - s) 0 with hH
  have hH0 : 0 < H := lt_of_lt_of_le (lt_of_lt_of_le one_pos hJ) hJh
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hH2 : (1 - s) * H ^ 2 = 1 := by
    rw [hH, heightLength, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hτ.ne'
  have key : ∀ (k : ℕ), k ≤ 200 → ∀ (v : cube a₀ n → ℝ) (d : cube a₀ n → ℕ),
      (∀ y, 0 ≤ v y) → (∑ y, ((d y : ℝ) / H) ^ (k : ℝ) * v y ≤ Cm k * H ^ 2) →
      ∑ y, ((d y : ℝ) / J) ^ k * ((1 - s) * v y) ≤ ∑ k ∈ Finset.range 201, 2 ^ k * |Cm k| := by
    intro k hk v d hv hsum
    have e : ∀ y, ((d y : ℝ) / J) ^ k * ((1 - s) * v y) = (H / J) ^ k * ((1 - s) * (((d y : ℝ) / H) ^ (k : ℝ) * v y)) := by
      intro y
      have e1 : (d y : ℝ) / J = (H / J) * ((d y : ℝ) / H) := by
        field_simp
      rw [e1, mul_pow, Real.rpow_natCast]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (1 - s) * ∑ y, ((d y : ℝ) / H) ^ (k : ℝ) * v y ≤ |Cm k| := by
      refine (mul_le_mul_of_nonneg_left hsum hτ.le).trans ?_
      rw [mul_left_comm, hH2, mul_one]
      exact le_abs_self _
    have h2 : (H / J) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (div_nonneg hH0.le hJ0.le) ((div_le_iff₀ hJ0).2 hh2) k
    refine (mul_le_mul h2 h1 ?_ (by positivity)).trans ?_
    · exact mul_nonneg hτ.le (Finset.sum_nonneg fun y _ => mul_nonneg
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hH0.le) _) (hv y))
    exact Finset.single_le_sum (f := fun k : ℕ => (2 : ℝ) ^ k * |Cm k|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (by omega))
  have hnorm : ∀ x y, ‖(((1 - s : ℝ) : ℂ) • K) x y‖ = (1 - s) * ‖K x y‖ := fun x y => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  refine DB_moments hJ0 (Finset.sum_nonneg fun _ _ => by positivity) (fun k hk x => ?_) fun k hk y => ?_
  · simp_rw [hnorm]
    exact key k hk (fun y => ‖K x y‖) (fun y => supDist x.1 y.1) (fun _ => norm_nonneg _)
      ((hmom k (Nat.cast_nonneg _)).1 x)
  · simp_rw [hnorm]
    exact key k hk (fun x => ‖K x y‖) (fun x => supDist x.1 y.1) (fun _ => norm_nonneg _)
      ((hmom k (Nat.cast_nonneg _)).2 y)

/-- The height at time `1 - J^{-2}` is `J`. -/
lemma heightLength_tau (hJ : 0 < J) : heightLength (tauOf J) 0 = J := by
  rw [heightLength, add_zero, tauOf, ← Real.rpow_mul hJ.le]
  norm_num

/-- A real symmetric or nonsymmetric matrix is bounded by its complexification. -/
lemma matOpNorm_le_cplx {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) : matOpNorm R ≤ ‖cplx R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => (v.ofLp i : ℂ) with hw
  have h1 : ‖w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hw]; simp
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx R) w‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, hw, QD.Lib.Cplx.cplx_mulVec]
    simp
  rw [← h2, ← h1, Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm _ _

/-! ### Separation of the boxes of the side partitions -/

/-- Intervals of at least `J` sites whose ranks differ by `K ≥ 1` are at distance at least `(K - 1) J`. -/
lemma sep_of_rank {s : Finset ℤ} (P : Finpartition s) (hP : ∀ I ∈ P.parts, ∃ u v : ℤ, I = Finset.Icc u v)
    (hcard : ∀ I ∈ P.parts, J ≤ (I.card : ℝ)) {I I' : Finset ℤ} (hI : I ∈ P.parts) (hI' : I' ∈ P.parts) {K : ℕ}
    (hK : 1 ≤ K) (h : sideRank P I' = sideRank P I + K) {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I') :
    ((K : ℝ) - 1) * J ≤ (y : ℝ) - x := by
  classical
  -- two distinct parts are ordered
  have hord : ∀ R ∈ P.parts, ∀ R' ∈ P.parts, R ≠ R' → ∀ a ∈ R, ∀ b ∈ R', a < b → ∀ a' ∈ R, ∀ b' ∈ R', a' < b' := by
    intro R hR R' hR' hne a ha b hb hab a' ha' b' hb'
    have hdis := Finset.disjoint_left.1 (P.disjoint hR hR' hne)
    obtain ⟨u, v, rfl⟩ := hP R hR
    obtain ⟨u', v', rfl⟩ := hP R' hR'
    simp only [Finset.mem_Icc] at ha hb ha' hb' hdis
    by_contra hlt
    rcases le_or_gt u' v with h1 | h1
    · refine hdis (a := max a u') (Finset.mem_Icc.2 ⟨le_max_of_le_left ha.1, max_le ha.2 h1⟩)
        (Finset.mem_Icc.2 ⟨le_max_right _ _, max_le ?_ ?_⟩)
      · exact hab.le.trans hb.2
      · exact hb.1.trans hb.2
    · omega
  set B : Finset ℤ → Finset (Finset ℤ) := fun R => P.parts.filter fun R' => ∀ a ∈ R', ∀ b ∈ R, a < b with hB
  have hrank : ∀ R, sideRank P R = (B R).card := fun R => rfl
  rw [hrank, hrank] at h
  have hne : I ≠ I' := by
    rintro rfl
    omega
  have hxy : x < y := by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact h1
    · exact absurd (h1 ▸ hy) (Finset.disjoint_left.1 (P.disjoint hI hI' hne) hx)
    · have hsub : B I' ⊆ B I := fun R hR => by
        rw [hB, Finset.mem_filter] at hR ⊢
        refine ⟨hR.1, fun a ha b hb => ?_⟩
        have h2 := hord I' hI' I hI hne.symm y hy x hx h1
        exact (hR.2 a ha y hy).trans (h2 y hy b hb)
      have := Finset.card_le_card hsub
      omega
  have hII : ∀ a ∈ I, ∀ b ∈ I', a < b := hord I hI I' hI' hne x hx y hy hxy
  -- the parts strictly between
  set D := (B I' \ B I).erase I with hD
  have hDc : K - 1 ≤ D.card := by
    have h1 : B I ⊆ B I' := fun R hR => by
      rw [hB, Finset.mem_filter] at hR ⊢
      exact ⟨hR.1, fun a ha b hb => (hR.2 a ha x hx).trans (hII x hx b hb)⟩
    have h2 : (B I' \ B I).card = K := by
      rw [Finset.card_sdiff_of_subset h1]
      omega
    rw [← h2]
    exact Finset.pred_card_le_card_erase
  have hDP : ∀ R ∈ D, R ∈ P.parts := fun R hR => by
    rw [hD, Finset.mem_erase, Finset.mem_sdiff, hB, Finset.mem_filter] at hR
    exact hR.2.1.1
  have hbetween : D.biUnion id ⊆ Finset.Ioo x y := by
    intro z hz
    obtain ⟨R, hR, hzR⟩ := Finset.mem_biUnion.1 hz
    have hRP := hDP R hR
    rw [hD, Finset.mem_erase, Finset.mem_sdiff] at hR
    obtain ⟨hRI, hRI', hRn⟩ := hR
    rw [hB, Finset.mem_filter] at hRI'
    refine Finset.mem_Ioo.2 ⟨?_, hRI'.2 z hzR y hy⟩
    have h3 : ¬ ∀ a ∈ R, ∀ b ∈ I, a < b := fun h3 => hRn (by rw [hB, Finset.mem_filter]; exact ⟨hRP, h3⟩)
    push Not at h3
    obtain ⟨a, ha, b, hb, hab⟩ := h3
    have hdis := Finset.disjoint_left.1 (P.disjoint hRP hI hRI)
    have hlt : b < a := lt_of_le_of_ne hab fun e => hdis ha (e ▸ hb)
    exact hord I hI R hRP hRI.symm b hb a ha hlt x hx z hzR
  have hcardU : (D.biUnion id).card = ∑ R ∈ D, R.card :=
    Finset.card_biUnion fun R hR R' hR' hne => P.disjoint (hDP R hR) (hDP R' hR') hne
  have h4 : ((K : ℝ) - 1) * J ≤ ((D.biUnion id).card : ℝ) := by
    rcases le_or_gt J 0 with hJ | hJ
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ hJ) (Nat.cast_nonneg _)
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [hcardU, Nat.cast_sum]
    refine le_trans ?_ (Finset.card_nsmul_le_sum D (fun R => (R.card : ℝ)) J fun R hR => hcard R (hDP R hR))
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hJ.le
    have : ((K - 1 : ℕ) : ℝ) ≤ D.card := by exact_mod_cast hDc
    rwa [Nat.cast_sub hK, Nat.cast_one] at this
  refine h4.trans ?_
  have h5 := Finset.card_le_card hbetween
  rw [Int.card_Ioo] at h5
  have h6 : ((D.biUnion id).card : ℤ) ≤ y - x := by omega
  exact_mod_cast h6

/-- **Block decay** of a matrix with bounded displacements, for the boxes of side partitions of side between `J` and `2J + 2`. -/
lemma exists_block_bound (hm : QD.M9MultiplierClaim.Stmt) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (J b : ℝ) (a₀ : Fin 3 → ℤ) (n : ℕ)
      (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))), IsAuxSidePartitions J a₀ n P → 0 < J →
      ∀ Z : Matrix (cube a₀ n) (cube a₀ n) ℂ, DB J b Z → ∀ (I I' : Fin 3 → Finset ℤ) (k : Fin 3 → ℤ),
        IsBoxOffset P I I' k → ‖cut (productBox I) (productBox I') Z‖ ≤
          κ * b * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) ^ (-200 : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := exists_sep hm
  obtain ⟨t₂, t₃, ht₂, ht₃, h2t, h3t⟩ : ∃ t₂ t₃ : ℝ, 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ (2 : ℝ) ^ 200 ≤ t₂ ∧ (3 : ℝ) ^ 200 ≤ t₃ :=
    ⟨_, _, pow_nonneg zero_le_two _, pow_nonneg zero_le_three _, le_rfl, le_rfl⟩
  refine ⟨t₂ + t₃ * κ, add_nonneg ht₂ (mul_nonneg ht₃ hκ), fun J b a₀ n P hP hJ Z hZ I I' k hk => ?_⟩
  set K := Finset.univ.sup fun i => (k i).natAbs with hK
  have hb := hZ.nonneg
  have h1K : (0 : ℝ) < 1 + K := by positivity
  have hrp : (1 + (K : ℝ)) ^ (-200 : ℝ) = ((1 + (K : ℝ)) ^ 200)⁻¹ := by
    rw [Real.rpow_neg h1K.le]
    norm_num
  rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1K _)]
  rcases le_or_gt K 1 with h1 | h2
  · have h3 : (1 + (K : ℝ)) ^ 200 ≤ t₂ := by
      refine (pow_le_pow_left₀ h1K.le ?_ _).trans h2t
      have : (K : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    refine (mul_le_mul ((norm_cut_le _ _ _).trans hZ.norm_le) h3 (pow_nonneg h1K.le _) hb).trans ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg ht₃ hκ)) hb
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (k i).natAbs
  rw [← hK] at hi
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast h2
  set a : ℝ := ((K : ℝ) - 1) * J with ha
  have ha0 : 0 < a := mul_pos (by linarith) hJ
  have hsep : ∀ x ∈ productBox I, ∀ y ∈ productBox I', a ≤ |((x i - y i : ℤ) : ℝ)| := by
    intro x hx y hy
    have hxi : x i ∈ I i := Fintype.mem_piFinset.1 hx i
    have hyi : y i ∈ I' i := Fintype.mem_piFinset.1 hy i
    obtain ⟨hI, hI', hr⟩ := hk i
    have hPI : ∀ R ∈ (P i).parts, ∃ u v : ℤ, R = Finset.Icc u v := fun R hR => (hP i R hR).1
    have hPc : ∀ R ∈ (P i).parts, J ≤ (R.card : ℝ) := fun R hR => (hP i R hR).2.1
    rcases le_total 0 (k i) with hk0 | hk0
    · have hr' : sideRank (P i) (I' i) = sideRank (P i) (I i) + K := by omega
      have h4 := sep_of_rank (P i) hPI hPc hI hI' (by omega) hr' hxi hyi
      push_cast
      rw [abs_sub_comm]
      exact h4.trans (le_abs_self _)
    · have hr' : sideRank (P i) (I i) = sideRank (P i) (I' i) + K := by omega
      have h4 := sep_of_rank (P i) hPI hPc hI' hI (by omega) hr' hyi hxi
      push_cast
      exact h4.trans (le_abs_self _)
  have h5 := h (cube a₀ n) J a Z i _ _ hJ ha0 hsep
  have h6 : (J / a) * (1 + (K : ℝ)) ≤ 3 := by
    have e : J / a = ((K : ℝ) - 1)⁻¹ := by
      rw [ha]
      field_simp
    rw [e, inv_mul_le_iff₀ (by linarith)]
    linarith
  have h7 : (J / a) ^ 200 * (1 + (K : ℝ)) ^ 200 ≤ t₃ := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (div_nonneg hJ.le ha0.le) h1K.le) h6 _).trans h3t
  refine (mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left (hZ i 200 le_rfl) ?_))
    (pow_nonneg h1K.le _)).trans ?_
  · exact mul_nonneg hκ (pow_nonneg (div_nonneg hJ.le ha0.le) _)
  have e : κ * (J / a) ^ 200 * b * (1 + (K : ℝ)) ^ 200 = κ * b * ((J / a) ^ 200 * (1 + (K : ℝ)) ^ 200) := by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h7 (mul_nonneg hκ hb)).trans ?_
  have e2 : κ * b * t₃ = (t₃ * κ) * b := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht₂) hb

end QD.M9Realrelative
