module

public import QD.Proofs.Propagation.ConstInputs

/-!
# Proposition 11.1: the initial event at a smaller order

  with (11.5) (`q₀ > 10¹³(q* + 1)`). Lemma 11.2 is applied at the
least admissible order `qMin q*`. The order `q₀` enters the initial event only through the profile of the crude bounds, and the
profile decreases in the order (Bernoulli: `(1 + a/q)^q` increases in `q`), so the initial event at `q₀` gives it at every
smaller positive order, in particular at `qMin q* ≤ q₀`.
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- `(1 + a/q')^{q'} ≤ (1 + a/q)^q` for `0 < q' ≤ q`, `a ≥ 0`. -/
lemma one_add_div_rpow_le {a q q' : ℝ} (ha : 0 ≤ a) (hq' : 0 < q') (hqq : q' ≤ q) :
    (1 + a / q') ^ q' ≤ (1 + a / q) ^ q := by
  have hq : 0 < q := hq'.trans_le hqq
  have hs : 0 ≤ a / q := div_nonneg ha hq.le
  have hp : 1 ≤ q / q' := (one_le_div hq').2 hqq
  have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ a / q by linarith) hp
  have e : q / q' * (a / q) = a / q' := by field_simp
  rw [e] at hb
  calc (1 + a / q') ^ q' ≤ ((1 + a / q) ^ (q / q')) ^ q' :=
        Real.rpow_le_rpow (by positivity) hb hq'.le
    _ = (1 + a / q) ^ q := by
        rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ q hq'.ne']

/-- **The profile decreases in the order.** -/
lemma profile_anti {Cpr q q' J : ℝ} (hC : 0 < Cpr) (hJ : 0 < J) (hq' : 0 < q') (hqq : q' ≤ q)
    (x y : Fin 3 → ℤ) : profile Cpr q J x y ≤ profile Cpr q' J x y := by
  have hq : 0 < q := hq'.trans_le hqq
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have ha : 0 ≤ (supDist x y : ℝ) / (Cpr * J) := div_nonneg hd (mul_pos hC hJ).le
  have e : ∀ p : ℝ, 0 < p → (supDist x y : ℝ) / (Cpr * p * J) = (supDist x y : ℝ) / (Cpr * J) / p := by
    intro p hp
    rw [div_div]
    ring_nf
  unfold profile
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  rw [e q hq, e q' hq']
  set a := (supDist x y : ℝ) / (Cpr * J)
  have hu : 0 < 1 + a / q := by positivity
  have hu' : 0 < 1 + a / q' := by positivity
  have h1 := one_add_div_rpow_le ha hq' hqq
  have e1 : ∀ (u p : ℝ), 0 < u → u ^ (-(p / 2)) = (u ^ p) ^ (-(1 / 2 : ℝ)) := by
    intro u p hu
    rw [← Real.rpow_mul hu.le]
    ring_nf
  rw [e1 _ q hu, e1 _ q' hu']
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)

/-- The crude bounds at the order `q` give them at every smaller positive order. -/
lemma crude_anti {Cpr q q' J R : ℝ} (hC : 0 < Cpr) (hJ : 0 < J) (hq' : 0 < q') (hqq : q' ≤ q) (hR : 0 ≤ R)
    {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G) : CrudeBoundsCore Cpr q' J R H G :=
  ⟨h.1, h.2.1, fun x y => (h.2.2 x y).trans (mul_le_mul_of_nonneg_left (profile_anti hC hJ hq' hqq _ _) hR)⟩

/-- **The initial event at the order `q` gives it at every smaller positive order.** -/
lemma initAt_anti {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp J μ η : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ} {q q' : ℕ}
    (hC : 0 < Cpr) (hJ : 0 < J) (hq' : 0 < q') (hqq : q' ≤ q) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : initAt S Cpr ν₀ Cemp q J μ 𝒢 η U H) : initAt S Cpr ν₀ Cemp q' J μ 𝒢 η U H := by
  have hR : 0 ≤ J ^ ν₀ := Real.rpow_nonneg hJ.le _
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqqr : (q' : ℝ) ≤ q := by exact_mod_cast hqq
  unfold initAt at h ⊢
  split_ifs at h ⊢
  · obtain ⟨E, hE, hH, hrk, g, hg, hcr, rest⟩ := h
    exact ⟨E, hE, hH, hrk, g, hg, crude_anti hC hJ hq'r hqqr hR hcr, rest⟩
  · obtain ⟨hH, hrk, gU, hg, hcr, rest⟩ := h
    exact ⟨hH, hrk, gU, hg, fun z hz => crude_anti hC hJ hq'r hqqr hR (hcr z hz), rest⟩

/-- `qMin q* ≤ q₀` for every admissible input order `q₀ > 10¹³(q* + 1)`. -/
lemma qMin_le {qStar q₀ : ℕ} (hq₀ : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀) : qMin qStar ≤ q₀ := by
  have h := (Nat.floor_lt (by positivity)).2 hq₀
  exact Nat.succ_le_of_lt h

/-- **The initial event at an admissible order `q₀` gives it at `qMin q*`.** -/
lemma initAt_qMin {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp J μ η : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ} {qStar q₀ : ℕ}
    (hC : 0 < Cpr) (hJ : 0 < J) (hq₀ : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : initAt S Cpr ν₀ Cemp q₀ J μ 𝒢 η U H) :
    initAt S Cpr ν₀ Cemp (qMin qStar) J μ 𝒢 η U H :=
  initAt_anti hC hJ (Nat.succ_pos _) (qMin_le hq₀) h

end QD.Propagation
