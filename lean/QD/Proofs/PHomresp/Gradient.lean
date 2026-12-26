module

public import QD.Proofs.PHomresp.Pointwise
public import QD.Proofs.PHomresp.Sample
public import QD.Proofs.PHomresp.WeakForm
public import QD.Lib.M11CorrectorFields.Agree

/-!
# Proposition 16.3: the trial pair and its gradient ((16.37), (16.38); proof of Proposition 16.3)

"take `v^a := Ψ̃_r + r^{-1}∑ᵢ v^{(i)}Ψ̃_{r,i}`, `w^a := r^{-1}∑ᵢ w^{(i)}Ψ̃_{r,i}`, `u^a := v^a + Jw^a`. … The estimates (16.30) and
(16.36) give `‖u^a - Ψ̃_r‖_{(r)} + ‖r(∂v^a, w^a) - ∑ᵢ Ψ̃_{r,i} p̃^{(i)}‖_{(r)} ≤ PR/r`. … Taylor's formula replaces
`r∂Ψ̃_r` by the sampled gradient with error at most `P/r` in normalized norm. The difference of `v^{(i)}Ψ̃_{r,i}` in direction `i'`
leaves, besides `Ψ̃_{r,i}∂_{i'}v^{(i)}`, the product of `v^{(i)}(x + e_{i'})` and `∂_{i'}Ψ̃_{r,i}(x)`. The latter factor is bounded
by `(P/r)(1 + |x|/r)^{-10}`."

The samples: `psiS x = Ψ(x/r)`, `psiD i x = ∂ᵢΨ(x/r)`; the correctors at the sample are lattice fields `Vc i, Wc i`; the corrected
fields `corrField i = (eᵢ + ∂Vc i, Wc i)`; `qField = ∑ᵢ psiD i · corrField i`. With the corrector fields bounded on the cells of a
partition of `Λ` by `K`:
* `cn_gradErr_sq_le`: `‖r(∂vᵃ, wᵃ) - qField‖²_{ℓ²(Λ)} ≤ 3(2^{10}P/r)² 16 · 2^{10}K²(1 + 2r)³`;
* `sum_trialErr_sq_le`: `∑_Λ |uᵃ - Ψ_r|² ≤ (P/r)² 36 · 2^{10}K²(1 + 2r)³`.
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

/-- `Ψ(x/r)`. -/
noncomputable def psiS (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : Site) : ℂ :=
  Ψ (samplePt r x)

/-- `∂ᵢΨ(x/r)`. -/
noncomputable def psiD (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (i : Fin 3) (x : Site) : ℂ :=
  dd Ψ 1 ![Site.toE (coordVec i)] (samplePt r x)

/-- The trial potential `vᵃ`. -/
noncomputable def trialV (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Vc : Fin 3 → Site → ℝ) (x : Site) : ℂ :=
  psiS r Ψ x + (r⁻¹ : ℂ) * ∑ i, (Vc i x : ℂ) * psiD r Ψ i x

/-- The trial scalar `wᵃ`. -/
noncomputable def trialW (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Wc : Fin 3 → Site → ℝ) (x : Site) : ℂ :=
  (r⁻¹ : ℂ) * ∑ i, (Wc i x : ℂ) * psiD r Ψ i x

/-- The corrected field `(eᵢ + ∂v^{(i)}, w^{(i)})` at the sample. -/
noncomputable def corrField (Vc Wc : Fin 3 → Site → ℝ) (i : Fin 3) : CField := fun x c =>
  match c with
  | some i' => (((if i = i' then 1 else 0 : ℝ) + Vc i (x + coordVec i') - Vc i x : ℝ) : ℂ)
  | none => (Wc i x : ℂ)

/-- `∑ᵢ Ψ̃_{r,i} p̃^{(i)}`. -/
noncomputable def qField (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Vc Wc : Fin 3 → Site → ℝ) : CField := fun x c =>
  ∑ i, psiD r Ψ i x * corrField Vc Wc i x c

/-- The restriction of a site function to `Λ`. -/
def restr (Λ : Finset Site) (f : Site → ℂ) : Λ → ℂ := fun x => f x.1

lemma siteValue_restr (f : Site → ℂ) {x : Site} (hx : x ∈ Λ) : siteValue (restr Λ f) x = f x := by
  simp [siteValue, restr, hx]

lemma toE_coordVec_norm (i : Fin 3) : ‖Site.toE (coordVec i)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases i <;> simp [Site.toE, coordVec, Fin.sum_univ_three]

lemma site_norm_coordVec (i : Fin 3) : Site.norm (coordVec i) = 1 :=
  toE_coordVec_norm i

lemma dd_zero_eq {F : EuclideanSpace ℝ (Fin 3) → ℂ} (y : EuclideanSpace ℝ (Fin 3)) : dd F 0 ![] y = F y := by
  simp [dd]

lemma dd_cons_smul {N : ℕ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : ContDiff ℝ N F) {n : ℕ} (hn : n < N) (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : dd F (n + 1) (Fin.cons (c • w) v) y = (c : ℂ) * dd F (n + 1) (Fin.cons w v) y := by
  rw [← fderiv_dd_apply hF hn, ← fderiv_dd_apply hF hn, map_smul, Complex.real_smul]

/-- The first difference of `Ψ_r` against the sampled derivative. -/
lemma norm_diff_psiS_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (x : Site) (i : Fin 3) :
    ‖(r : ℂ) * (psiS r Ψ (x + coordVec i) - psiS r Ψ x) - psiD r Ψ i x‖ ≤ 2 ^ 10 * P * wt r x / r := by
  have hr0 : 0 < r := by linarith
  have h := norm_dd_sample_taylor_le hΨ hD hr0 (n := 0) (by norm_num) ![] x (coordVec i)
    (by rw [site_norm_coordVec]; exact hr)
  rw [dd_zero_eq, dd_zero_eq, dd_cons_smul hΨ (by norm_num), site_norm_coordVec] at h
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  have e : (r : ℂ) * (psiS r Ψ (x + coordVec i) - psiS r Ψ x) - psiD r Ψ i x =
      (r : ℂ) * (Ψ (samplePt r (x + coordVec i)) - Ψ (samplePt r x) -
        ((r⁻¹ : ℝ) : ℂ) * dd Ψ (0 + 1) (Fin.cons (Site.toE (coordVec i)) ![]) (samplePt r x)) := by
    have hc : (Fin.cons (Site.toE (coordVec i)) ![] : Fin 1 → EuclideanSpace ℝ (Fin 3)) = ![Site.toE (coordVec i)] := by
      funext j
      fin_cases j
      rfl
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [hc, psiS, psiS, psiD]
    push_cast
    rw [mul_sub _ (Ψ (samplePt r (x + coordVec i)) - Ψ (samplePt r x)), inv_mul_eq_div, mul_div_cancel₀ _ hr']
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  calc r * ‖Ψ (samplePt r (x + coordVec i)) - Ψ (samplePt r x) -
        ((r⁻¹ : ℝ) : ℂ) * dd Ψ (0 + 1) (Fin.cons (Site.toE (coordVec i)) ![]) (samplePt r x)‖
      ≤ r * (2 ^ 10 * P * wt r x * (1 / r) ^ 2) := by gcongr
    _ = 2 ^ 10 * P * wt r x / r := by
        field_simp

/-- The first difference of a sampled derivative. -/
lemma norm_diff_psiD_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (x : Site) (i i' : Fin 3) : ‖psiD r Ψ i (x + coordVec i') - psiD r Ψ i x‖ ≤ 2 ^ 10 * P * wt r x / r := by
  have hr0 : 0 < r := by linarith
  have h := norm_dd_sample_sub_le hΨ hD hr0 (n := 1) (by norm_num) ![Site.toE (coordVec i)] (x := x)
    (y := x + coordVec i') (x₀ := x) (by rw [sub_self, QD.Lib.M11CorrectorFields.siteNorm_zero]; linarith)
    (by rw [add_sub_cancel_left, site_norm_coordVec]; exact hr)
  rw [add_sub_cancel_left, site_norm_coordVec] at h
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, toE_coordVec_norm, mul_one] at h
  unfold psiD
  calc ‖dd Ψ 1 ![Site.toE (coordVec i)] (samplePt r (x + coordVec i')) - dd Ψ 1 ![Site.toE (coordVec i)] (samplePt r x)‖
      ≤ 2 ^ 10 * P * wt r x * (1 / r) := h
    _ = 2 ^ 10 * P * wt r x / r := by ring

lemma norm_psiD_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound 3 P Ψ) (hr : 0 < r) (i : Fin 3) (x : Site) :
    ‖psiD r Ψ i x‖ ≤ P * wt r x := by
  have h := norm_dd_sample_le hD hr (n := 1) (by norm_num) ![Site.toE (coordVec i)] x
  unfold psiD
  simpa [toE_coordVec_norm] using h

/-- The edge component of the gradient error at an internal bond. -/
lemma gradErr_some_eq (r : ℝ) (hr : r ≠ 0) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Vc Wc : Fin 3 → Site → ℝ) (x : Site) (i' : Fin 3) :
    (r : ℂ) * (trialV r Ψ Vc (x + coordVec i') - trialV r Ψ Vc x) - qField r Ψ Vc Wc x (some i') =
      ((r : ℂ) * (psiS r Ψ (x + coordVec i') - psiS r Ψ x) - psiD r Ψ i' x) +
        ∑ i, (Vc i (x + coordVec i') : ℂ) * (psiD r Ψ i (x + coordVec i') - psiD r Ψ i x) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [trialV, qField, corrField, Fin.sum_univ_three]
  fin_cases i' <;> simp <;> field_simp <;> ring

lemma decay_P_nonneg {N : ℕ} {P : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound N P F) : 0 ≤ P := by
  have h := hD 0 (Nat.zero_le _) 0
  have : 0 ≤ P * (1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖) ^ (-10 : ℤ) := (norm_nonneg _).trans h
  simpa using this

lemma sum_fin4 (a : ℝ) (b : Fin 3 → ℝ) : ∑ k : Fin 4, |(Fin.cons a b : Fin 4 → ℝ) k| = |a| + ∑ i, |b i| := by
  rw [Fin.sum_univ_succ]
  rfl

/-- The pointwise bound of the edge component of the gradient error. -/
lemma norm_gradErr_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (Vc Wc : Fin 3 → Site → ℝ) (hvan : ∀ x ∈ Λ, ∀ i', x + coordVec i' ∉ Λ → ∀ i, psiD r Ψ i x = 0)
    {x : Site} (hx : x ∈ Λ) (i' : Fin 3) :
    ‖((r : ℂ) • pOf Λ (restr Λ (trialV r Ψ Vc)) (restr Λ (trialW r Ψ Wc)) - qField r Ψ Vc Wc) x (some i')‖ ≤
      2 ^ 10 * P / r * wt r x * ∑ k : Fin 4,
        |(Fin.cons (1 : ℝ) (fun i => Vc i (x + coordVec i')) : Fin 4 → ℝ) k| := by
  have hr0 : 0 < r := by linarith
  have hP := decay_P_nonneg hD
  rw [sum_fin4, abs_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pOf]
  by_cases hin : x + coordVec i' ∈ Λ
  · simp only [hx, hin, and_self, ↓reduceIte]
    rw [siteValue_restr _ hin, siteValue_restr _ hx, mul_sub, ← mul_sub,
      gradErr_some_eq r hr0.ne' Ψ Vc Wc x i']
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_diff_psiS_le hΨ hD hr x i'
    have h2 : ‖∑ i, (Vc i (x + coordVec i') : ℂ) * (psiD r Ψ i (x + coordVec i') - psiD r Ψ i x)‖ ≤
        ∑ i, |Vc i (x + coordVec i')| * (2 ^ 10 * P * wt r x / r) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_diff_psiD_le hΨ hD hr x i i') (abs_nonneg _)
    calc _ ≤ 2 ^ 10 * P * wt r x / r + ∑ i, |Vc i (x + coordVec i')| * (2 ^ 10 * P * wt r x / r) := add_le_add h1 h2
      _ = 2 ^ 10 * P / r * wt r x * (1 + ∑ i, |Vc i (x + coordVec i')|) := by
          rw [← Finset.sum_mul]
          ring
  · simp only [hin, and_false, ↓reduceIte]
    rw [mul_zero, zero_sub, norm_neg]
    have : qField r Ψ Vc Wc x (some i') = 0 := Finset.sum_eq_zero fun i _ => by
      rw [hvan x hx i' hin i, zero_mul]
    rw [this, norm_zero]
    have := (wt_pos hr0 x).le
    positivity

/-- **The gradient error** (second half of (16.38)). -/
theorem cn_gradErr_sq_le {P r K : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (hK : 1 ≤ K)
    (Vc Wc : Fin 3 → Site → ℝ) (hV : ∀ i j, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Vc i (x + coordVec j)) ≤ K)
    (hvan : ∀ x ∈ Λ, ∀ i', x + coordVec i' ∉ Λ → ∀ i, psiD r Ψ i x = 0) :
    cn Λ ((r : ℂ) • pOf Λ (restr Λ (trialV r Ψ Vc)) (restr Λ (trialW r Ψ Wc)) - qField r Ψ Vc Wc) ^ 2 ≤
      3 * ((2 ^ 10 * P / r) ^ 2 * 4 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3)) := by
  have hr0 : 0 < r := by linarith
  set D := (r : ℂ) • pOf Λ (restr Λ (trialV r Ψ Vc)) (restr Λ (trialW r Ψ Wc)) - qField r Ψ Vc Wc with hDdef
  have hnone : ∀ x ∈ Λ, D x none = 0 := by
    intro x hx
    simp only [hDdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pOf, siteValue_restr _ hx, trialW, qField, corrField]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hr', one_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [cn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have e : ∑ x ∈ Λ, ∑ c, ‖D x c‖ ^ 2 = ∑ i', ∑ x ∈ Λ, ‖D x (some i')‖ ^ 2 := by
    have h1 : ∀ x ∈ Λ, ∑ c, ‖D x c‖ ^ 2 = ∑ i', ‖D x (some i')‖ ^ 2 := fun x hx => by
      rw [Fintype.sum_option, hnone x hx, norm_zero]
      ring
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_comm
  rw [e]
  have hi' : ∀ i', ∑ x ∈ Λ, ‖D x (some i')‖ ^ 2 ≤ (2 ^ 10 * P / r) ^ 2 * 4 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := by
    intro i'
    have h := sum_norm_sq_le (a := 2 ^ 10 * P / r) (K := K) hr0 Pt hdiam
      (fun k x => (Fin.cons (1 : ℝ) (fun i => Vc i (x + coordVec i')) : Fin 4 → ℝ) k)
      (fun k Q hQ => by
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [Fin.cons_zero]
          rw [boxRms_one (Pt.nonempty_of_mem_parts hQ)]
          exact hK
        · simp only [Fin.cons_succ]
          exact hV i i' Q hQ)
      (F := fun x => D x (some i')) (fun x hx => norm_gradErr_le hΨ hD hr Vc Wc hvan hx i')
    simpa using h
  calc ∑ i', ∑ x ∈ Λ, ‖D x (some i')‖ ^ 2 ≤ ∑ _i' : Fin 3, (2 ^ 10 * P / r) ^ 2 * 4 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) :=
        Finset.sum_le_sum fun i' _ => hi' i'
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- **The trial error** (first half of (16.38)): `∑_Λ |uᵃ - Ψ_r|²`. -/
theorem sum_trialErr_sq_le {P r J K : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (Vc Wc : Fin 3 → Site → ℝ) (hV : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Vc i x) ≤ K)
    (hW : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => J * Wc i x) ≤ K) :
    ∑ x ∈ Λ, ‖trialV r Ψ Vc x + (J : ℂ) * trialW r Ψ Wc x - psiS r Ψ x‖ ^ 2 ≤
      (P / r) ^ 2 * 6 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := by
  have hr0 : 0 < r := by linarith
  have hP := decay_P_nonneg hD
  set g : Fin 6 → Site → ℝ := fun k x => Fin.append (fun i : Fin 3 => Vc i x) (fun i : Fin 3 => J * Wc i x) k with hg
  have h := sum_norm_sq_le (a := P / r) (K := K) hr0 Pt hdiam g
    (fun k Q hQ => by
      refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_) k
      · simp only [hg, Fin.append_left]
        exact hV i Q hQ
      · simp only [hg, Fin.append_right]
        exact hW i Q hQ)
    (F := fun x => trialV r Ψ Vc x + (J : ℂ) * trialW r Ψ Wc x - psiS r Ψ x) (fun x _ => by
      have e : trialV r Ψ Vc x + (J : ℂ) * trialW r Ψ Wc x - psiS r Ψ x =
          (r⁻¹ : ℂ) * ∑ i, ((Vc i x : ℂ) + ((J * Wc i x : ℝ) : ℂ)) * psiD r Ψ i x := by
        simp only [trialV, trialW, Fin.sum_univ_three]
        push_cast
        ring
      rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hs : ∑ k : Fin 6, |g k x| = ∑ i : Fin 3, |Vc i x| + ∑ i : Fin 3, |J * Wc i x| := by
        simp only [hg]
        rw [Fin.sum_univ_add (a := 3) (b := 3)]
        simp only [Fin.append_left, Fin.append_right]
      rw [hs]
      have hb : ‖∑ i, ((Vc i x : ℂ) + ((J * Wc i x : ℝ) : ℂ)) * psiD r Ψ i x‖ ≤
          ∑ i, (|Vc i x| + |J * Wc i x|) * (P * wt r x) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        refine mul_le_mul ?_ (norm_psiD_le hD hr0 i x) (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc r⁻¹ * ‖∑ i, ((Vc i x : ℂ) + ((J * Wc i x : ℝ) : ℂ)) * psiD r Ψ i x‖
          ≤ r⁻¹ * ∑ i, (|Vc i x| + |J * Wc i x|) * (P * wt r x) := by gcongr
        _ = P / r * wt r x * (∑ i : Fin 3, |Vc i x| + ∑ i : Fin 3, |J * Wc i x|) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
            ring)
  simpa using h

end QD.PHomresp
