module

public import QD.Proofs.PHomresp.APart

/-!
# Proposition 16.3: the `Σ`-part of the residual

"There is no boundary term because the support of `Ψ̃_{r,i}` is separated from the faces. The differences commute and `Σ_i` is
antisymmetric. Hence only the differences of `Ψ̃_{r,i}` remain."

For lattice tensors `Sᵢ(x)` antisymmetric in their two indices, and `ψᵢ` vanishing off the inner sites of `Λ` (`IsInner`),
`∑_{x,i'} conj(p'_{i'}(x)) ∑ᵢ ψᵢ(x) ∑_k (Sᵢ(x - e_k)_{ki'} - Sᵢ(x)_{ki'})` equals
`∑ᵢ ∑_{k,i'} ∑_x Sᵢ(x)_{ki'} conj(p'_{i'}(x + e_k)) (ψᵢ(x + e_k) - ψᵢ(x))` (`sigpart_eq`), which is at most
`2^{10}P/r ∑ᵢ∑_{k,i'} ‖wt Sᵢ,_{ki'}‖ cn(p')` (`norm_sigpart_le`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

/-- `x` and its neighbours `x + e_k`, `x + e_k + e_l`, `x - e_k` lie in `Λ`. -/
def IsInner (Λ : Finset Site) (x : Site) : Prop :=
  x ∈ Λ ∧ ∀ k l, x + coordVec k ∈ Λ ∧ x + coordVec k + coordVec l ∈ Λ ∧ x - coordVec k ∈ Λ

/-- The `Σ`-part of the residual. -/
noncomputable def sigTerm (Λ : Finset Site) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (S : Fin 3 → Site → Fin 3 → Fin 3 → ℝ) (p' : CField) : ℂ :=
  ∑ x ∈ Λ, ∑ i', conj (p' x (some i')) *
    ∑ i, psiD r Ψ i x * ((∑ k, (S i (x - coordVec k) k i' - S i x k i') : ℝ) : ℂ)

/-- What remains of the `Σ`-part. -/
noncomputable def sigRem (Λ : Finset Site) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (S : Fin 3 → Site → Fin 3 → Fin 3 → ℝ) (p' : CField) : ℂ :=
  ∑ i, ∑ k, ∑ i', ∑ x ∈ Λ, (S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) *
    (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x)

lemma pOf_supp (v' w' : Λ → ℂ) : ∀ x ∉ Λ, ∀ c, pOf Λ v' w' x c = 0 := fun x hx c => by
  cases c with
  | none => simp [pOf, siteValue, hx]
  | some i => simp [pOf, hx]

lemma pOf_some_of (v' w' : Λ → ℂ) {x : Site} {i : Fin 3} (hx : x ∈ Λ) (hx' : x + coordVec i ∈ Λ) :
    pOf Λ v' w' x (some i) = siteValue v' (x + coordVec i) - siteValue v' x := by
  simp [pOf, hx, hx']

/-- The second difference of the test potential is symmetric. -/
lemma second_diff_symm (v' w' : Λ → ℂ) {x : Site} (hx : IsInner Λ x) (k l : Fin 3) :
    pOf Λ v' w' (x + coordVec k) (some l) - pOf Λ v' w' x (some l) =
      pOf Λ v' w' (x + coordVec l) (some k) - pOf Λ v' w' x (some k) := by
  obtain ⟨h0, h⟩ := hx
  rw [pOf_some_of v' w' (h k l).1 (h k l).2.1, pOf_some_of v' w' h0 (h l k).1,
    pOf_some_of v' w' (h l k).1 (h l k).2.1, pOf_some_of v' w' h0 (h k l).1]
  have e : x + coordVec k + coordVec l = x + coordVec l + coordVec k := by abel
  rw [e]
  ring

/-- **The `Σ`-part reduces to the differences of `ψ`.** -/
theorem sigpart_eq (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (S : Fin 3 → Site → Fin 3 → Fin 3 → ℝ) (hS : ∀ i x k l, S i x k l = -S i x l k)
    (p' : CField) (hsupp : ∀ x ∉ Λ, ∀ c, p' x c = 0)
    (hsym : ∀ x, IsInner Λ x → ∀ k l, p' (x + coordVec k) (some l) - p' x (some l) =
      p' (x + coordVec l) (some k) - p' x (some k))
    (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner Λ x) :
    sigTerm Λ r Ψ S p' = sigRem Λ r Ψ S p' := by
  -- the summands as finitely supported functions
  set H : Fin 3 → Fin 3 → Site → ℂ := fun i i' x => conj (p' x (some i')) * psiD r Ψ i x with hH
  have hHfin : ∀ i i', (Function.support (H i i')).Finite := fun i i' =>
    support_finite_of (S := Λ) fun x hx => by simp [hH, hsupp x hx]
  have hSfin : ∀ i i' k, (Function.support fun x => H i i' x * (S i x k i' : ℂ)).Finite := fun i i' k =>
    (hHfin i i').subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have hSfin' : ∀ i i' k, (Function.support fun x => H i i' x * (S i (x - coordVec k) k i' : ℂ)).Finite :=
    fun i i' k => (hHfin i i').subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have hTfin : ∀ i i' k, (Function.support fun x => H i i' (x + coordVec k) * (S i x k i' : ℂ)).Finite :=
    fun i i' k => ((hHfin i i').preimage (Function.Injective.injOn (add_left_injective (coordVec k)))).subset
      fun x hx => by
        intro h0
        exact hx (by simp [h0])
  -- step 1: expand into finsums over each index triple
  have e1 : sigTerm Λ r Ψ S p' = ∑ i, ∑ i', ∑ k, ∑ᶠ x, H i i' x * ((S i (x - coordVec k) k i' : ℂ) - S i x k i') := by
    set F : Fin 3 → Fin 3 → Fin 3 → Site → ℂ := fun i i' k x => H i i' x * ((S i (x - coordVec k) k i' : ℂ) - S i x k i')
      with hF
    calc sigTerm Λ r Ψ S p' = ∑ x ∈ Λ, ∑ i, ∑ i', ∑ k, F i i' k x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [hF, hH]
          ring
      _ = ∑ i, ∑ x ∈ Λ, ∑ i', ∑ k, F i i' k x := Finset.sum_comm
      _ = ∑ i, ∑ i', ∑ x ∈ Λ, ∑ k, F i i' k x := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ i', ∑ k, ∑ x ∈ Λ, F i i' k x :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k _ => ?_
          exact sum_eq_finsum Λ fun x hx => by simp [hF, hH, hsupp x hx]
  -- step 2: summation by parts in `k`
  have e2 : ∀ i i' k, ∑ᶠ x, H i i' x * ((S i (x - coordVec k) k i' : ℂ) - S i x k i') =
      ∑ᶠ x, (H i i' (x + coordVec k) - H i i' x) * (S i x k i' : ℂ) := fun i i' k => by
    simp only [mul_sub, sub_mul]
    rw [finsum_sub_distrib (hSfin' i i' k) (hSfin i i' k),
      finsum_sub_distrib (hTfin i i' k) (hSfin i i' k)]
    congr 1
    rw [← finsum_add_right (fun x => H i i' x * (S i (x - coordVec k) k i' : ℂ)) (coordVec k)]
    simp only [add_sub_cancel_right]
  -- step 3: split the difference of `H`
  have e3 : ∀ i i' k x, (H i i' (x + coordVec k) - H i i' x) * (S i x k i' : ℂ) =
      (S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) * (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x) +
        (S i x k i' : ℂ) * (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) := by
    intro i i' k x
    simp only [hH, map_sub]
    ring
  -- step 4: the antisymmetric part vanishes
  have e4 : ∀ i x, ∑ i', ∑ k, (S i x k i' : ℂ) * (conj (p' (x + coordVec k) (some i') - p' x (some i')) *
      psiD r Ψ i x) = 0 := by
    intro i x
    by_cases hψ : psiD r Ψ i x = 0
    · simp [hψ]
    · have hin := hvan x i hψ
      rw [Finset.sum_comm]
      have h := sum_antisymm_symm (fun k i' => (S i x k i' : ℂ))
        (fun k i' => conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x)
        (fun k l => by rw [hS i x k l]; push_cast; ring)
        (fun k l => by rw [hsym x hin k l])
      exact h
  have hz : ∀ i k x, x ∉ Λ → psiD r Ψ i x = 0 ∧ psiD r Ψ i (x + coordVec k) = 0 := fun i k x hx => by
    constructor
    · by_contra h
      exact hx (hvan x i h).1
    · by_contra h
      have := ((hvan _ i h).2 k k).2.2
      rw [add_sub_cancel_right] at this
      exact hx this
  have hrem : ∀ i i' k, (Function.support fun x => (S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) *
      (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x)).Finite := fun i i' k =>
    support_finite_of (S := Λ) fun x hx => by
      rw [(hz i k x hx).1, (hz i k x hx).2, sub_zero, mul_zero]
  have hantifin : ∀ i i' k, (Function.support fun x => (S i x k i' : ℂ) *
      (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x)).Finite := fun i i' k =>
    support_finite_of (S := Λ) fun x hx => by
      have : psiD r Ψ i x = 0 := by
        by_contra h
        exact hx (hvan x i h).1
      rw [this, mul_zero, mul_zero]
  rw [e1]
  simp only [e2, e3]
  have e5 : ∀ i, ∑ i', ∑ k, ∑ᶠ x, ((S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) *
      (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x) + (S i x k i' : ℂ) *
        (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x)) =
      ∑ k, ∑ i', ∑ x ∈ Λ, (S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) *
        (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x) := fun i => by
    simp only [fun i' k => finsum_add_distrib (hrem i i' k) (hantifin i i' k), Finset.sum_add_distrib]
    have h0 : ∑ i', ∑ k, ∑ᶠ x, (S i x k i' : ℂ) *
        (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) = 0 := by
      have hfs : ∀ i' k, ∑ᶠ x, (S i x k i' : ℂ) *
          (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) =
          ∑ x ∈ Λ, (S i x k i' : ℂ) * (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) :=
        fun i' k => (sum_eq_finsum Λ fun x hx => by rw [(hz i k x hx).1, mul_zero, mul_zero]).symm
      simp only [hfs]
      calc _ = ∑ i', ∑ x ∈ Λ, ∑ k, (S i x k i' : ℂ) *
            (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) :=
            Finset.sum_congr rfl fun i' _ => Finset.sum_comm
        _ = ∑ x ∈ Λ, ∑ i', ∑ k, (S i x k i' : ℂ) *
            (conj (p' (x + coordVec k) (some i') - p' x (some i')) * psiD r Ψ i x) := Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun x _ => e4 i x
    rw [h0, add_zero]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => ?_)
    refine (sum_eq_finsum Λ fun x hx => ?_).symm
    rw [(hz i k x hx).1, (hz i k x hx).2, sub_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => e5 i]
  rfl

/-- A sum of a field over a translate of `Λ` is at most its sum over `Λ`, for fields vanishing off `Λ`. -/
lemma sum_shift_le (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : ∀ x ∉ Λ, f x = 0) (e : Site) :
    ∑ x ∈ Λ, f (x + e) ≤ ∑ x ∈ Λ, f x := by
  have h1 : ∑ x ∈ Λ, f (x + e) = ∑ y ∈ Λ.map (Equiv.addRight e).toEmbedding, f y := by
    rw [Finset.sum_map]
    rfl
  rw [h1, ← Finset.sum_subset (Finset.inter_subset_left (s₁ := Λ.map (Equiv.addRight e).toEmbedding) (s₂ := Λ))
    fun y _ hy => hz y fun h => hy (Finset.mem_inter.2 ⟨by assumption, h⟩)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hf y

lemma sum_shift_norm_sq_le (p' : CField) (hsupp : ∀ x ∉ Λ, ∀ c, p' x c = 0) (e : Site) (c : Option (Fin 3)) :
    ∑ x ∈ Λ, ‖p' (x + e) c‖ ^ 2 ≤ cn Λ p' ^ 2 := by
  rw [cn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (sum_shift_le (fun x => ‖p' x c‖ ^ 2) (fun _ => sq_nonneg _) (fun x hx => by simp [hsupp x hx]) e).trans ?_
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun c => ‖p' x c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ c)

/-- **The bound of what remains of the `Σ`-part.** -/
theorem norm_sigRem_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (S : Fin 3 → Site → Fin 3 → Fin 3 → ℝ) (p' : CField) (hsupp : ∀ x ∉ Λ, ∀ c, p' x c = 0) :
    ‖sigRem Λ r Ψ S p'‖ ≤
      2 ^ 10 * P / r * ∑ i, ∑ k, ∑ i', √(∑ x ∈ Λ, (wt r x * S i x k i') ^ 2) * cn Λ p' := by
  unfold sigRem
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
  have hpt : ∀ x ∈ Λ, ‖(S i x k i' : ℂ) * conj (p' (x + coordVec k) (some i')) *
      (psiD r Ψ i (x + coordVec k) - psiD r Ψ i x)‖ ≤
      2 ^ 10 * P / r * (|wt r x * S i x k i'| * ‖p' (x + coordVec k) (some i')‖) := fun x _ => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have h := norm_diff_psiD_le hΨ hD hr x i k
    have hw := (wt_pos (by linarith : (0 : ℝ) < r) x).le
    rw [abs_mul, abs_of_nonneg hw]
    calc |S i x k i'| * ‖p' (x + coordVec k) (some i')‖ * ‖psiD r Ψ i (x + coordVec k) - psiD r Ψ i x‖
        ≤ |S i x k i'| * ‖p' (x + coordVec k) (some i')‖ * (2 ^ 10 * P * wt r x / r) := by gcongr
      _ = 2 ^ 10 * P / r * (wt r x * |S i x k i'| * ‖p' (x + coordVec k) (some i')‖) := by ring
  have hP : 0 ≤ 2 ^ 10 * P / r := by
    have := decay_P_nonneg hD
    have : 0 < r := by linarith
    positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.mul_sum]
  gcongr
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Λ (fun x => |wt r x * S i x k i'|) fun x => ‖p' (x + coordVec k) (some i')‖
  simp only [sq_abs] at hcs
  refine hcs.trans ?_
  gcongr
  rw [← Real.sqrt_sq (cn_nonneg p')]
  exact Real.sqrt_le_sqrt (sum_shift_norm_sq_le p' hsupp _ _)

end QD.PHomresp
