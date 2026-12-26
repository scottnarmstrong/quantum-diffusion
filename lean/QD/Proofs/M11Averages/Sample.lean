module

public import QD.Proofs.M11Averages.Transfer
public import QD.Proofs.M11Averages.Norm

/-!
# Lemma 16.10: the box bounds on one sample

At a sample with the facts of `EllipticClaim` and translation covariance, for a box `Q` with sides at least
`ℓ ≥ (k + 2)(4R + 2 + N)`: "On every sample the fields at `x` are functions of the inputs in `J^{123}`-balls ... the bounds
follow from the restriction to the enlargement of `Q` by `J^{123}`, `‖p̃‖ ≤ (1 - q)^{-1}`, (16.24) and
(16.29)". With `K = (1 - q)^{-1}`, `q = √(1 - 2α(1 - α)c)`:
`‖p̃‖_{2,Q} ≤ 6K`, `R^{-1}‖v‖_{2,Q} ≤ 6K`, `‖Y_0‖_{2,Q} ≤ 6b`, `R^{-1}‖Σ_0‖_{2,Q} ≤ 6b` (`|ϖ_J - ρ| ≤ b`),
`‖Y_i‖_{2,Q} ≤ 6(6K + 8)`, `R^{-1}‖Σ_i‖_{2,Q} ≤ 12(2K + 4)` (`|a_j| ≤ 2`).
-/

@[expose] public section

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.InputShift

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ} {ω : Input M} {α : ℝ}

/-- `q = √(1 - 2α(1 - α)c)`. -/
noncomputable def qrate (α c : ℝ) : ℝ := √(1 - 2 * α * (1 - α) * c)

lemma qrate_nonneg : 0 ≤ qrate α c := Real.sqrt_nonneg _

lemma qrate_lt_one (h0 : 0 < α) (h1 : α < 1) (hc : 0 < c) : qrate α c < 1 := by
  rw [qrate, Real.sqrt_lt' one_pos]
  nlinarith [mul_pos (mul_pos h0 (sub_pos.2 h1)) hc]

lemma nrm_le_of_pt_le {κ κ' : Type*} [Fintype κ] [Fintype κ'] {A : Finset Site} {f : Site → κ → ℝ}
    {g : Site → κ' → ℝ} (h : ∀ x, ∑ c, f x c ^ 2 ≤ ∑ c, g x c ^ 2) : nrm A f ≤ nrm A g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => h x)

lemma nrm_le_add_of_pt {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ''] {A : Finset Site}
    {f : Site → κ → ℝ} {g : Site → κ' → ℝ} {h : Site → κ'' → ℝ}
    (hp : ∀ x, ∑ c, f x c ^ 2 ≤ ∑ c, g x c ^ 2 + ∑ c, h x c ^ 2) : nrm A f ≤ nrm A g + nrm A h := by
  have h1 : nrm A f ≤ √(nrm A g ^ 2 + nrm A h ^ 2) := by
    rw [nrm_sq, nrm_sq, ← Finset.sum_add_distrib]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => hp x)
  refine h1.trans (Real.sqrt_le_iff.2 ⟨add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _), ?_⟩)
  nlinarith [mul_nonneg (nrm_nonneg A g) (nrm_nonneg A h)]

lemma sq_le_of_abs_le {t b : ℝ} (h : |t| ≤ b) : t ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg t) h 2

lemma sqrt_R2_le (R : ℕ) {m : ℝ} (hm : m ≤ 1) : √((R : ℝ) ^ 2 * m) ≤ R := by
  refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
  nlinarith [sq_nonneg (R : ℝ)]

lemma sqrt_card_enl_le {Q : Finset Site} {ℓ : ℝ} (hQ : IsBoxWithSidesAtLeast ℓ Q) {r : ℕ} (hr : (r : ℝ) ≤ ℓ)
    {S : Finset Site} (hS : S ⊆ enl Q r) : √(S.card : ℝ) ≤ 6 * √(Q.card : ℝ) := by
  have h : (S.card : ℝ) ≤ 27 * Q.card := (Nat.cast_le.2 (Finset.card_le_card hS)).trans (card_enl_le hQ hr)
  calc √(S.card : ℝ) ≤ √(27 * Q.card) := Real.sqrt_le_sqrt h
    _ = √27 * √(Q.card : ℝ) := Real.sqrt_mul (by norm_num) _
    _ ≤ 6 * √(Q.card : ℝ) := by
      gcongr
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

lemma nonempty_of_box {Q : Finset Site} {ℓ : ℝ} (hQ : IsBoxWithSidesAtLeast ℓ Q) : Q.Nonempty := by
  obtain ⟨lo, hi, hle, rfl, _⟩ := hQ
  exact Finset.nonempty_Icc.2 hle

lemma boxRms_le_div {κ : Type*} [Fintype κ] {Q : Finset Site} {F : Site → κ → ℝ} {m : ℝ} {R : ℝ} (hR : 0 < R)
    (hQ : Q.Nonempty) (h : nrm Q F ≤ R * m * √(Q.card : ℝ)) : R⁻¹ * boxRms Q F ≤ m := by
  have h1 := boxRms_le hQ h
  rw [inv_mul_le_iff₀ hR]
  linarith

lemma enl3 (Q : Finset Site) (a b d : ℕ) : enl (enl (enl Q a) b) d ⊆ enl Q (a + b + d) :=
  (enl_mono (enl_enl Q a b) le_rfl).trans (enl_enl Q (a + b) d)

/-- The unit field `(e_i, 0)` of the construction. -/
abbrev uF (i : Fin 3) : Input M → Option (Fin 3) → ℝ := QD.Lib.M11CorrectorFields.unitField i

section Bounds

variable (hω : SampleOK sol E J N c ε ω)
  (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
  (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
  (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) (hdeg : (phiRPoly R).natDegree ≤ 2 * R)
  (hq : qrate α c < 1)

include hω hα0 hα1 hR h0R hpoly hdeg in
lemma nrm_projK_le (A : Finset Site) (g : EdgeScalarField Site) :
    nrm A (opProj R (kstep sol E J N ω α g)) ≤ qrate α c * nrm (enl A (4 * R + 2 + N)) g := by
  refine (nrm_local_le (hasRange_opProj hdeg) (l2_opProj hR h0R hpoly) A _).trans ?_
  rw [Real.sqrt_one, one_mul]
  refine (nrm_local_le (hasRange_kstep α) (l2_kstep hω hα0 hα1) _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (nrm_mono (enl_enl A _ _) g) (Real.sqrt_nonneg _)

lemma sum_unitField (i : Fin 3) (ω' : Input M) : ∑ a, uF (M := M) i ω' a ^ 2 = 1 := by
  rw [Fintype.sum_option]
  change (0 : ℝ) ^ 2 + ∑ j, (Pi.single i 1 : Fin 3 → ℝ) j ^ 2 = 1
  rw [Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
  simp

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq in
/-- **`‖p̃_m‖_{A} ≤ (1 - q)^{-1}|A_{mρ}|^{1/2}`.** -/
lemma nrm_iterF_le (i : Fin 3) (m : ℕ) (A : Finset Site) :
    nrm A (lat (iterF sol E J α R (uF i) m) ω) ≤
      1 / (1 - qrate α c) * √((enl A (m * (4 * R + 2 + N))).card : ℝ) :=
  nrm_iter_le (e := lat (uF i) ω) (T := fun g => opProj R (kstep sol E J N ω α g))
    (p := fun m => lat (iterF sol E J α R (uF i) m) ω) zero_le_one qrate_nonneg hq
    (fun A => nrm_le_of_pt zero_le_one fun x => by rw [one_pow]; exact (sum_unitField i _).le)
    (nrm_projK_le hω hα0 hα1 hR h0R hpoly hdeg) rfl (fun k => lat_iterF hω hcov α R _ k) m A

variable {Q : Finset Site} {ℓ : ℝ} (hQ : IsBoxWithSidesAtLeast ℓ Q) {k : ℕ}
  (hk : (((k + 2) * (4 * R + 2 + N) : ℕ) : ℝ) ≤ ℓ)

include hQ hk in
lemma six_le {S : Finset Site} {r : ℕ} (hr : r ≤ (k + 2) * (4 * R + 2 + N)) (hS : S ⊆ enl Q r) :
    √(S.card : ℝ) ≤ 6 * √(Q.card : ℝ) :=
  sqrt_card_enl_le hQ ((Nat.cast_le.2 hr).trans hk) hS

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk in
/-- `‖p̃‖_{2,Q} ≤ 6K`. -/
lemma rms_pt (i : Fin 3) :
    boxRms Q (lat (iterF sol E J α R (uF i) (k + 1)) ω) ≤ 6 * (1 / (1 - qrate α c)) := by
  have h1q : 0 < 1 - qrate α c := by linarith
  refine boxRms_le (nonempty_of_box hQ) ((nrm_iterF_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq i (k + 1) Q).trans ?_)
  rw [mul_comm 6, mul_assoc]
  refine mul_le_mul_of_nonneg_left (six_le hQ hk (by nlinarith) subset_rfl) (by positivity)

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk in
/-- `R^{-1}‖v‖_{2,Q} ≤ 6K`. -/
lemma rms_v (i : Fin 3) :
    (R : ℝ)⁻¹ * boxRms Q (fun x (_ : Unit) => corrV sol E J α R i k (inputShift x ω)) ≤ 6 * (1 / (1 - qrate α c)) := by
  have h1q : 0 < 1 - qrate α c := by linarith
  have hK : 0 ≤ 1 / (1 - qrate α c) := by positivity
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  refine boxRms_le_div hR0 (nonempty_of_box hQ) ?_
  have e : (fun x (_ : Unit) => corrV sol E J α R i k (inputShift x ω)) =
      opPot R (kstep sol E J N ω α (lat (iterF sol E J α R (uF i) k) ω)) := by
    rw [← lat_kF hω hcov]
    exact lat_potential R _
  rw [e]
  refine (nrm_local_le (hasRange_opPot hdeg) (l2_opPot hR h0R hpoly) Q _).trans ?_
  have h2 := nrm_local_le (hasRange_kstep α) (l2_kstep hω hα0 hα1) (enl Q (4 * R + 1))
    (lat (iterF sol E J α R (uF i) k) ω)
  have h3 := nrm_iterF_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq i k (enl (enl Q (4 * R + 1)) N)
  have h4 := six_le hQ hk (by nlinarith) (enl3 Q (4 * R + 1) N (k * (4 * R + 2 + N)))
  have hsR : √((R : ℝ) ^ 2 / 3) ≤ R := by
    rw [div_eq_mul_one_div]
    exact sqrt_R2_le R (by norm_num)
  have hql : qrate α c ≤ 1 := hq.le
  change √((R : ℝ) ^ 2 / 3) * _ ≤ _
  calc √((R : ℝ) ^ 2 / 3) * nrm (enl Q (4 * R + 1)) (kstep sol E J N ω α (lat (iterF sol E J α R (uF i) k) ω))
      ≤ R * (qrate α c * (1 / (1 - qrate α c) * (6 * √(Q.card : ℝ)))) := by
        refine mul_le_mul hsR (h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) qrate_nonneg)) (nrm_nonneg _ _)
          (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left h4 hK
    _ ≤ R * (1 * (1 / (1 - qrate α c) * (6 * √(Q.card : ℝ)))) := by
        gcongr
    _ = R * (6 * (1 / (1 - qrate α c))) * √(Q.card : ℝ) := by ring

end Bounds

end QD.M11Averages
