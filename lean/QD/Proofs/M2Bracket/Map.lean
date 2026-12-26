module

public import QD.Defs.M2.Ito
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The map from the Brownian coordinates to the trace field (proof of Lemma 6.5), and its dual

`∑_ι u_ι ⟨G V_ι G⟩ = ⟨G Z₀ G⟩` with `Z₀ = ∑_ι u_ι V_ι`; its Euclidean norm is at most `7 ‖X⁺‖ ‖Z₀‖_HS`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M2Bracket

open QD.Lib.MatrixNorms

/-- A bilinear form of a nonnegative real matrix is bounded by its operator norm. -/
lemma bilin_le {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) (a b : m → ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) :
    ∑ i, ∑ j, a i * X i j * b j ≤ ‖cplx X‖ * √(∑ j, b j ^ 2) := by
  have h1 := sum_norm_sq_mulVec_le (cplx X) (fun j => (b j : ℂ))
  have e : ∀ i, (cplx X *ᵥ fun j => (b j : ℂ)) i = ((∑ j, X i j * b j : ℝ) : ℂ) := by
    intro i
    simp [Matrix.mulVec, dotProduct, cplx]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => ∑ j, X i j * b j)
  have h3 : (∑ i, a i * ∑ j, X i j * b j) ^ 2 ≤ (‖cplx X‖ * √(∑ j, b j ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine h2.trans ?_
    exact (mul_le_mul ha h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4 := abs_le_of_sq_le_sq h3 (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h4)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- If each index has at most one preimage in `T`, pushing forward does not increase the `ℓ²` norm. -/
lemma sum_sq_fiber_le {α β : Type*} [Fintype β] [DecidableEq β] (T : Finset α) (f : α → β)
    (hf : Set.InjOn f T) (n : α → ℝ) :
    ∑ y, (∑ p ∈ T with f p = y, n p) ^ 2 ≤ ∑ p ∈ T, n p ^ 2 := by
  rw [← Finset.sum_fiberwise T f (fun p => n p ^ 2)]
  refine Finset.sum_le_sum fun y _ => ?_
  have hc : (T.filter fun p => f p = y).card ≤ 1 := by
    refine Finset.card_le_one.2 fun p hp q hq => ?_
    rw [Finset.mem_filter] at hp hq
    exact hf hp.1 hq.1 (hp.2.trans hq.2.symm)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (T.filter fun p => f p = y) (fun _ => (1 : ℝ)) n
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
  exact_mod_cast hc

/-- One shift: Cauchy–Schwarz over `x', x` (proof of Lemma 6.5). -/
lemma shift_le {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (a : m → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha : ∑ i, a i ^ 2 ≤ 1) (T : Finset (m × m))
    (h1 : Set.InjOn Prod.fst (T : Set (m × m))) (h2 : Set.InjOn Prod.snd (T : Set (m × m)))
    (n : m × m → ℝ) (hn : ∀ p, 0 ≤ n p) :
    ∑ x', ∑ p ∈ T, a x' * (n p * √(X x' p.1 * X p.2 x')) ≤ ‖cplx X‖ * √(∑ p ∈ T, n p ^ 2) := by
  set R := ‖cplx X‖ * √(∑ p ∈ T, n p ^ 2) with hR
  have hR0 : 0 ≤ R := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hA : ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.1 q.2.1 * n q.2 ≤ R := by
    have e : ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.1 q.2.1 * n q.2 =
        ∑ i, ∑ j, a i * X i j * ∑ p ∈ T with p.1 = j, n p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_fiberwise T Prod.fst]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2]
    rw [e]
    refine (bilin_le X a _ ha).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.sqrt_le_sqrt (sum_sq_fiber_le T _ h1 n)
  have hB : ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.2.2 q.1 * n q.2 ≤ R := by
    have e : ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.2.2 q.1 * n q.2 =
        ∑ i, ∑ j, a i * X.transpose i j * ∑ p ∈ T with p.2 = j, n p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_fiberwise T Prod.snd]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2, Matrix.transpose_apply]
    have ht : ‖cplx X.transpose‖ = ‖cplx X‖ := by
      have : cplx X.transpose = (cplx X)ᴴ := by
        ext i j
        simp [cplx]
      rw [this, Matrix.l2_opNorm_conjTranspose]
    rw [e]
    refine (bilin_le X.transpose a _ ha).trans ?_
    rw [ht]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_sq_fiber_le T _ h2 n)) (norm_nonneg _)
  have hcs : (∑ q ∈ Finset.univ ×ˢ T, a q.1 * (n q.2 * √(X q.1 q.2.1 * X q.2.2 q.1))) ^ 2 ≤
      (∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.1 q.2.1 * n q.2) *
        ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.2.2 q.1 * n q.2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun q _ => mul_nonneg (mul_nonneg (ha0 _) (hX _ _)) (hn _))
      (fun q _ => mul_nonneg (mul_nonneg (ha0 _) (hX _ _)) (hn _)) (fun q _ => le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hX _ _) (hX _ _))]
    ring
  rw [Finset.sum_product] at hcs
  have hB0 : 0 ≤ ∑ q ∈ Finset.univ ×ˢ T, a q.1 * X q.2.2 q.1 * n q.2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (ha0 _) (hX _ _)) (hn _)
  have h3 := hcs.trans (mul_le_mul hA hB hB0 hR0)
  rw [← sq] at h3
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 hR0)

/-- `|Tr (Z A B)| ≤ ‖Z‖_HS ‖A‖_HS ‖B‖_HS`, entrywise. -/
lemma norm_triple_le {κ : Type*} [Fintype κ] (A Z B : Matrix κ κ ℂ) :
    ‖∑ a, ∑ b, ∑ c, A a b * Z b c * B c a‖ ≤
      √(∑ b, ∑ c, ‖Z b c‖ ^ 2) * (√(∑ a, ∑ b, ‖A a b‖ ^ 2) * √(∑ c, ∑ a, ‖B c a‖ ^ 2)) := by
  have e : ∑ a, ∑ b, ∑ c, A a b * Z b c * B c a = ∑ q : κ × κ, Z q.1 q.2 * ∑ a, A a q.1 * B q.2 a := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hAB : ∑ q : κ × κ, ‖∑ a, A a q.1 * B q.2 a‖ ^ 2 ≤
      (∑ a, ∑ b, ‖A a b‖ ^ 2) * ∑ c, ∑ a, ‖B c a‖ ^ 2 := by
    have h : ∀ q : κ × κ, ‖∑ a, A a q.1 * B q.2 a‖ ^ 2 ≤ (∑ a, ‖A a q.1‖ ^ 2) * ∑ a, ‖B q.2 a‖ ^ 2 := by
      intro q
      have h0 : ‖∑ a, A a q.1 * B q.2 a‖ ≤ ∑ a, ‖A a q.1‖ * ‖B q.2 a‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    refine (Finset.sum_le_sum fun q _ => h q).trans_eq ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun a b => ‖A a b‖ ^ 2), Finset.sum_mul_sum]
  rw [e, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Fintype.sum_prod_type' (f := fun b c => ‖Z b c‖ ^ 2)]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAB) (Real.sqrt_nonneg _)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The seven shifts. -/
@[expose] def shift : Option (Fin 3 × Bool) → Fin 3 → ℤ
  | none => 0
  | some (i, b) => if b then coordVec i else -coordVec i

/-- The trace-field map (proof of Lemma 6.5): for `Z` with blocks only at the seven shifts,
`‖⟨G Z G⟩‖₂ ≤ 7 ‖X⁺‖ ‖Z‖_HS`. -/
lemma sum_norm_sq_siteTraces_le (G Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hZ : ∀ p q : Λ × Fin M, Z p q ≠ 0 → ∃ d, q.1.1 = p.1.1 + shift d) :
    ∑ x, ‖siteTraces (G * Z * G) x‖ ^ 2 ≤
      (7 * ‖twoRes G Gᴴ‖) ^ 2 * ∑ p, ∑ q, ‖Z p q‖ ^ 2 := by
  classical
  set g : Λ → Λ → ℝ := fun x y => ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 with hg
  set X : Matrix Λ Λ ℝ := fun x y => (M : ℝ)⁻¹ * g x y with hXd
  have hg0 : ∀ x y, 0 ≤ g x y := fun x y =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : ∀ x y, 0 ≤ X x y := fun x y => mul_nonneg (by positivity) (hg0 x y)
  have hXc : twoRes G Gᴴ = cplx X := by
    ext x y
    change (M : ℂ)⁻¹ * ∑ a, ∑ b, G (x, a) (y, b) * conj (G (x, a) (y, b)) = ((X x y : ℝ) : ℂ)
    simp only [hXd, hg, Complex.mul_conj']
    push_cast
    rfl
  set z : Λ × Λ → ℝ := fun p => √(∑ a : Fin M, ∑ b : Fin M, ‖Z (p.1, a) (p.2, b)‖ ^ 2) with hz
  set T : Option (Fin 3 × Bool) → Finset (Λ × Λ) :=
    fun d => Finset.univ.filter fun p => p.2.1 = p.1.1 + shift d with hT
  have hz0 : ∀ p, 0 ≤ z p := fun p => Real.sqrt_nonneg _
  have hzsq : ∑ p : Λ × Λ, z p ^ 2 = ∑ p, ∑ q, ‖Z p q‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ y, z (x, y) ^ 2 = ∑ a : Fin M, ∑ b : Fin M, ‖Z (x, a) (y, b)‖ ^ 2 := fun y =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [this, Fintype.sum_prod_type]
    exact Finset.sum_comm
  -- the pointwise bound
  have hpt : ∀ x', ‖siteTraces (G * Z * G) x'‖ ≤ ∑ d, ∑ p ∈ T d, z p * √(X x' p.1 * X p.2 x') := by
    intro x'
    have e : siteTraces (G * Z * G) x' = (M : ℂ)⁻¹ * ∑ p : Λ × Λ,
        ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, G (x', a) (p.1, b) * Z (p.1, b) (p.2, c) * G (p.2, c) (x', a) := by
      unfold siteTraces siteTrace
      congr 1
      have : ∀ a : Fin M, (G * Z * G) (x', a) (x', a) =
          ∑ p : Λ × Λ, ∑ b : Fin M, ∑ c : Fin M, G (x', a) (p.1, b) * Z (p.1, b) (p.2, c) * G (p.2, c) (x', a) := by
        intro a
        simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
      simp_rw [this]
      rw [Finset.sum_comm]
    have hterm : ∀ p : Λ × Λ,
        (M : ℝ)⁻¹ * ‖∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M,
          G (x', a) (p.1, b) * Z (p.1, b) (p.2, c) * G (p.2, c) (x', a)‖ ≤
        z p * √(X x' p.1 * X p.2 x') := by
      intro p
      have h := norm_triple_le (κ := Fin M) (fun a b => G (x', a) (p.1, b)) (fun b c => Z (p.1, b) (p.2, c))
        (fun c a => G (p.2, c) (x', a))
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      have hsq : √(X x' p.1 * X p.2 x') = (M : ℝ)⁻¹ * (√(g x' p.1) * √(g p.2 x')) := by
        rw [hXd]
        have : (M : ℝ)⁻¹ * g x' p.1 * ((M : ℝ)⁻¹ * g p.2 x') =
            ((M : ℝ)⁻¹) ^ 2 * (g x' p.1 * g p.2 x') := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (hg0 _ _)]
      rw [hsq]
      simp only [hz, hg]
      ring
    have hsupp : ∀ p : Λ × Λ, z p * √(X x' p.1 * X p.2 x') ≤
        ∑ d, if p ∈ T d then z p * √(X x' p.1 * X p.2 x') else 0 := by
      intro p
      have hnn : ∀ d, 0 ≤ if p ∈ T d then z p * √(X x' p.1 * X p.2 x') else 0 := fun d => by
        split_ifs
        · exact mul_nonneg (hz0 p) (Real.sqrt_nonneg _)
        · exact le_rfl
      by_cases h : z p = 0
      · rw [h, zero_mul]
        simp
      · have : ∃ d, p ∈ T d := by
          by_contra hc
          push Not at hc
          refine h ?_
          have h0 : ∀ a b : Fin M, Z (p.1, a) (p.2, b) = 0 := by
            intro a b
            by_contra hne
            obtain ⟨d, hd⟩ := hZ _ _ hne
            exact hc d (by simpa [hT] using hd)
          simp [hz, h0]
        obtain ⟨d, hd⟩ := this
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun d _ => hnn d) (Finset.mem_univ d))
        rw [ite_eq_left hd]
    rw [e, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p _ => (hterm p).trans (hsupp p)).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- duality against a nonnegative unit vector
  set v : Λ → ℝ := fun x => ‖siteTraces (G * Z * G) x‖ with hv
  set V := ∑ x, v x ^ 2 with hV
  set N := ∑ p, ∑ q, ‖Z p q‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change V ≤ (7 * ‖twoRes G Gᴴ‖) ^ 2 * N
  rcases hV0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) hN0
  have hs : 0 < √V := Real.sqrt_pos.2 h
  set a : Λ → ℝ := fun x => v x / √V with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => div_nonneg (norm_nonneg _) hs.le
  have ha1 : ∑ x, a x ^ 2 ≤ 1 := by
    simp only [ha, div_pow, Real.sq_sqrt hV0, ← Finset.sum_div]
    rw [← hV, div_self h.ne']
  have hav : ∑ x, a x * v x = √V := by
    have : ∀ x, a x * v x = v x ^ 2 / √V := fun x => by rw [ha]; ring
    simp_rw [this]
    rw [← Finset.sum_div, ← hV, Real.div_sqrt]
  have hshift : ∀ d, ∑ x', ∑ p ∈ T d, a x' * (z p * √(X x' p.1 * X p.2 x')) ≤ ‖cplx X‖ * √N := by
    intro d
    have inj1 : Set.InjOn Prod.fst (T d : Set (Λ × Λ)) := by
      intro p hp q hq hpq
      simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      refine Prod.ext hpq (Subtype.ext ?_)
      rw [hp, hq, hpq]
    have inj2 : Set.InjOn Prod.snd (T d : Set (Λ × Λ)) := by
      intro p hp q hq hpq
      simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      refine Prod.ext (Subtype.ext ?_) hpq
      rw [hpq, hq] at hp
      exact (add_right_cancel hp).symm
    refine (shift_le X hX0 a ha0 ha1 (T d) inj1 inj2 z hz0).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq hzsq
  have hfin : √V ≤ 7 * ‖cplx X‖ * √N := by
    rw [← hav]
    have h1 : ∑ x, a x * v x ≤ ∑ d, ∑ x', ∑ p ∈ T d, a x' * (z p * √(X x' p.1 * X p.2 x')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_left (hpt x) (ha0 x)).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    refine h1.trans ((Finset.sum_le_sum fun d _ => hshift d).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have h2 := pow_le_pow_left₀ hs.le hfin 2
  rwa [Real.sq_sqrt hV0, mul_pow, Real.sq_sqrt hN0, ← hXc] at h2

end QD.M2Bracket
