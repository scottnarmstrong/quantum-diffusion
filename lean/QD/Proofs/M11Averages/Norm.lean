module

public import QD.Proofs.M11Averages.Count
public import QD.Defs.M11.Fields
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

/-!
# Lemma 16.10: local norms on finite sets of sites

`nrm A f = (∑_{x ∈ A} ∑_c f(x)_c²)^{1/2}`: the triangle inequality, monotonicity in `A`, local operators
(`nrm A (Tf) ≤ √L · nrm (A_r) f`, from `local_le`), the iteration bound "`‖p̃‖_{2,Q_r} ≲ (1 - q)^{-1}|Q_{r'}|^{1/2}`"
(`nrm_iter_le`), `‖F‖_{2,Q} = nrm Q F / |Q|^{1/2}`, and `|Q_r| ≤ 27|Q|` for a box `Q` with sides at least `r`
("the restriction to the enlargement of `Q` by `J^{123}`").
-/

@[expose] public section

namespace QD.M11Averages

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The `ℓ²` norm of a lattice field over a finite set of sites. -/
noncomputable def nrm (A : Finset Site) (f : Site → κ → ℝ) : ℝ :=
  √(∑ x ∈ A, ∑ c, f x c ^ 2)

lemma nrm_nonneg (A : Finset Site) (f : Site → κ → ℝ) : 0 ≤ nrm A f :=
  Real.sqrt_nonneg _

lemma sumsq_nonneg (A : Finset Site) (f : Site → κ → ℝ) : 0 ≤ ∑ x ∈ A, ∑ c, f x c ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nrm_sq (A : Finset Site) (f : Site → κ → ℝ) : nrm A f ^ 2 = ∑ x ∈ A, ∑ c, f x c ^ 2 :=
  Real.sq_sqrt (sumsq_nonneg A f)

lemma nrm_add_le (A : Finset Site) (f g : Site → κ → ℝ) : nrm A (f + g) ≤ nrm A f + nrm A g := by
  have hcs : ∑ p ∈ A ×ˢ (Finset.univ : Finset κ), f p.1 p.2 * g p.1 p.2 ≤
      √(∑ p ∈ A ×ˢ (Finset.univ : Finset κ), f p.1 p.2 ^ 2) * √(∑ p ∈ A ×ˢ (Finset.univ : Finset κ), g p.1 p.2 ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
  change _ ≤ nrm A f * nrm A g at hcs
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (nrm_nonneg A f) (nrm_nonneg A g), ?_⟩
  have e : ∑ x ∈ A, ∑ c, (f + g) x c ^ 2 =
      nrm A f ^ 2 + nrm A g ^ 2 + 2 * ∑ x ∈ A, ∑ c, f x c * g x c := by
    rw [nrm_sq, nrm_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [Pi.add_apply]; ring
  rw [e]
  nlinarith

lemma nrm_neg (A : Finset Site) (f : Site → κ → ℝ) : nrm A (-f) = nrm A f := by
  simp [nrm]

lemma nrm_sub_le (A : Finset Site) (f g : Site → κ → ℝ) : nrm A (f - g) ≤ nrm A f + nrm A g := by
  rw [sub_eq_add_neg, ← nrm_neg A g]
  exact nrm_add_le A f (-g)

lemma nrm_mono {A B : Finset Site} (h : A ⊆ B) (f : Site → κ → ℝ) : nrm A f ≤ nrm B f :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A field with `∑_c f(x)_c² ≤ b²` at every site. -/
lemma nrm_le_of_pt {A : Finset Site} {f : Site → κ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ∑ c, f x c ^ 2 ≤ b ^ 2) :
    nrm A f ≤ b * √(A.card : ℝ) := by
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ x ∈ A, ∑ c, f x c ^ 2 ≤ ∑ _x ∈ A, b ^ 2 := Finset.sum_le_sum fun x _ => h x
    _ = b ^ 2 * A.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Local operators** in the norm. -/
lemma nrm_local_le {T : (Site → κ → ℝ) → Site → κ' → ℝ} {r : ℕ} {L : ℝ} (hT : HasRange T r) (hL : HasL2Bound T L)
    (A : Finset Site) (f : Site → κ → ℝ) : nrm A (T f) ≤ √L * nrm (enl A r) f := by
  rw [nrm, nrm, ← Real.sqrt_mul' _ (sumsq_nonneg _ _)]
  exact Real.sqrt_le_sqrt (local_le hT hL A f)

/-- **The iteration bound.** -/
lemma nrm_iter_le {e : Site → κ → ℝ} {T : (Site → κ → ℝ) → Site → κ → ℝ} {p : ℕ → Site → κ → ℝ} {b q : ℝ} {ρ : ℕ}
    (hb : 0 ≤ b) (hq0 : 0 ≤ q) (hq1 : q < 1) (he : ∀ A, nrm A e ≤ b * √((A.card : ℕ) : ℝ))
    (hT : ∀ A g, nrm A (T g) ≤ q * nrm (enl A ρ) g) (h0 : p 0 = e) (hs : ∀ k, p (k + 1) = e + T (p k)) (k : ℕ)
    (A : Finset Site) : nrm A (p k) ≤ b / (1 - q) * √((enl A (k * ρ)).card : ℝ) := by
  have h1q : 0 < 1 - q := by linarith
  have hge : b ≤ b / (1 - q) := le_div_self hb h1q (by linarith)
  induction k generalizing A with
  | zero =>
    rw [h0]
    refine (he A).trans (mul_le_mul hge (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity))
    exact_mod_cast Finset.card_le_card (self_subset_enl A _)
  | succ k ih =>
    set E := enl A ((k + 1) * ρ)
    have hAE : ((A.card : ℕ) : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card (self_subset_enl A _ |>.trans
      (enl_mono le_rfl (Nat.zero_le _)))
    have hEE : ((enl (enl A ρ) (k * ρ)).card : ℝ) ≤ E.card := by
      refine by exact_mod_cast Finset.card_le_card ((enl_enl A ρ (k * ρ)).trans (enl_mono le_rfl (by ring_nf; omega)))
    rw [hs]
    refine (nrm_add_le A _ _).trans ?_
    have h2 := (hT A (p k)).trans (mul_le_mul_of_nonneg_left (ih (enl A ρ)) hq0)
    have h3 : b * √((A.card : ℕ) : ℝ) ≤ b * √(E.card : ℝ) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAE) hb
    have h4 : q * (b / (1 - q) * √((enl (enl A ρ) (k * ρ)).card : ℝ)) ≤ q * (b / (1 - q) * √(E.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEE) (by positivity)) hq0
    have e : b * √(E.card : ℝ) + q * (b / (1 - q) * √(E.card : ℝ)) = b / (1 - q) * √(E.card : ℝ) := by
      field_simp
      ring
    linarith [he A]

/-- `‖F‖_{2,Q} = nrm Q F / |Q|^{1/2}`. -/
lemma boxRms_eq (Q : Finset Site) (F : Site → κ → ℝ) : boxRms Q F = nrm Q F / √(Q.card : ℝ) := by
  rw [boxRms, nrm, Real.sqrt_mul' _ (sumsq_nonneg Q F), Real.sqrt_inv, inv_mul_eq_div]

lemma boxRms_le {Q : Finset Site} {F : Site → κ → ℝ} {m : ℝ} (hQ : Q.Nonempty) (h : nrm Q F ≤ m * √(Q.card : ℝ)) :
    boxRms Q F ≤ m := by
  rw [boxRms_eq]
  have : 0 < √(Q.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hQ.card_pos)
  rwa [div_le_iff₀ this]

/-! ### Enlarged boxes -/

lemma card_box (lo hi : Site) : ((box lo hi).card : ℝ) = ∏ i, ((hi i + 1 - lo i).toNat : ℝ) := by
  rw [box, Pi.card_Icc]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by rw [Int.card_Icc]

lemma enl_box_subset (lo hi : Site) (r : ℕ) : enl (box lo hi) r ⊆ box (lo - fun _ => (r : ℤ)) (hi + fun _ => (r : ℤ)) :=
  fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_enl.1 hy
    rw [box, Finset.mem_Icc] at hx ⊢
    have h := (supDist_le_iff (r := r)).1 hxy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hx.1 i
      have := abs_le.1 (h i)
      simp only [Pi.sub_apply]
      linarith
    · have := hx.2 i
      have := abs_le.1 (h i)
      simp only [Pi.add_apply]
      linarith

/-- **`|Q_r| ≤ 27|Q|`** for a box `Q` with sides at least `r`. -/
lemma card_enl_le {Q : Finset Site} {ℓ : ℝ} (hQ : IsBoxWithSidesAtLeast ℓ Q) {r : ℕ} (hr : (r : ℝ) ≤ ℓ) :
    ((enl Q r).card : ℝ) ≤ 27 * Q.card := by
  obtain ⟨lo, hi, hle, rfl, hs⟩ := hQ
  refine (Nat.cast_le.2 (Finset.card_le_card (enl_box_subset lo hi r))).trans ?_
  rw [card_box, card_box, show (27 : ℝ) = ∏ _i : Fin 3, (3 : ℝ) by simp; norm_num, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  have hli : lo i ≤ hi i := hle i
  have hsi : (r : ℝ) ≤ ((hi i - lo i + 1 : ℤ) : ℝ) := hr.trans (hs i)
  have hsi' : (r : ℤ) ≤ hi i - lo i + 1 := by exact_mod_cast hsi
  have e1 : ((((hi + fun _ => (r : ℤ)) : Site) i + 1 - ((lo - fun _ => (r : ℤ)) : Site) i).toNat : ℝ) =
      ((hi i - lo i + 1 + 2 * r : ℤ) : ℝ) := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show hi i + r + 1 - (lo i - r) = hi i - lo i + 1 + 2 * r by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have e2 : ((hi i + 1 - lo i).toNat : ℝ) = ((hi i - lo i + 1 : ℤ) : ℝ) := by
    rw [show hi i + 1 - lo i = hi i - lo i + 1 by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [e1, e2]
  push_cast at hsi ⊢
  linarith

end QD.M11Averages
