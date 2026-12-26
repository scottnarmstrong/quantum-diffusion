module

public import QD.Proofs.M11Averages.Sample

/-!
# Lemma 16.10: the box bounds on one sample for the residuals and the tensors (proof of Lemma 16.10)

Continuing `Sample`: `‖Y_0‖_{2,Q} ≤ 6b`, `R^{-1}‖Σ_0‖_{2,Q} ≤ 6b` for `|ϖ_J - ρ| ≤ b` ((16.24) for `Σ_0`),
`‖Y_i‖_{2,Q} ≤ 6(6K + 8)` and `R^{-1}‖Σ_i‖_{2,Q} ≤ 12(2K + 4)` for `|a_j| ≤ 2` ((16.29): the edge part of `Y_i`
is `Φ_R(𝓛)y + ∂Υ_R(𝓛)∂*y`, `y = (B_Jp̃)_e - a`).
-/

@[expose] public section

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.InputShift

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ} {ω : Input M} {α : ℝ}

lemma sqrt_four_R2 (R : ℕ) : √(4 * (R : ℝ) ^ 2) = 2 * R := by
  rw [show 4 * (R : ℝ) ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)]

section Bounds

variable (hω : SampleOK sol E J N c ε ω)
  (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
  (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
  (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) (hdeg : (phiRPoly R).natDegree ≤ 2 * R)
  (hq : qrate α c < 1) {Q : Finset Site} {ℓ : ℝ} (hQ : IsBoxWithSidesAtLeast ℓ Q) {k : ℕ}
  (hk : (((k + 2) * (4 * R + 2 + N) : ℕ) : ℝ) ≤ ℓ)

section Mass

variable {ρm b : ℝ} (hb : 0 ≤ b) (hg : ∀ ω', |auxMass sol E J ω' 0 - ρm| ≤ b)

include hb hg in
lemma nrm_mass_le (A : Finset Site) :
    nrm A (fun x (_ : Unit) => auxMass sol E J (inputShift x ω) 0 - ρm) ≤ b * √(A.card : ℝ) :=
  nrm_le_of_pt hb fun x => by
    rw [sum_unit]
    exact sq_le_of_abs_le (hg _)

include hR h0R hpoly hdeg hQ hk hb hg in
/-- `‖Y_0‖_{2,Q} ≤ 6b`. -/
lemma rms_Y0 : boxRms Q (fun x (_ : Unit) => corrRes0 sol E J R ρm (inputShift x ω)) ≤ 6 * b := by
  refine boxRms_le (nonempty_of_box hQ) ?_
  rw [corrRes0_eq sol E J h0R ρm, lat_phiROp]
  refine (nrm_local_le (hasRange_opPhi hdeg) (l2_opPhi hR hpoly) Q _).trans ?_
  rw [Real.sqrt_one, one_mul]
  refine (nrm_mass_le hb hg _).trans ?_
  rw [mul_comm 6 b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (six_le hQ hk (by nlinarith) subset_rfl) hb

include hR h0R hpoly hdeg hQ hk hb hg in
/-- `R^{-1}‖Σ_0‖_{2,Q} ≤ 6b`. -/
lemma rms_Sig0 : (R : ℝ)⁻¹ * boxRms Q (fun x => corrSig0 sol E J R ρm (inputShift x ω)) ≤ 6 * b := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  refine boxRms_le_div hR0 (nonempty_of_box hQ) ?_
  change nrm Q (lat (massField R fun ω' => auxMass sol E J ω' 0 - ρm) ω) ≤ _
  rw [lat_massField]
  refine (nrm_local_le (hasRange_opGrad hdeg) (l2_opGrad hR h0R hpoly) Q _).trans ?_
  have hsR : √((R : ℝ) ^ 2 / 3) ≤ R := by
    rw [div_eq_mul_one_div]
    exact sqrt_R2_le R (by norm_num)
  have h1 := (nrm_mass_le (ω := ω) hb hg (enl Q (4 * R + 1))).trans
    (mul_le_mul_of_nonneg_left (six_le hQ hk (by nlinarith) subset_rfl) hb)
  calc √((R : ℝ) ^ 2 / 3) * nrm (enl Q (4 * R + 1)) (fun x (_ : Unit) => auxMass sol E J (inputShift x ω) 0 - ρm)
      ≤ R * (b * (6 * √(Q.card : ℝ))) := mul_le_mul hsR h1 (nrm_nonneg _ _) (Nat.cast_nonneg _)
    _ = R * (6 * b) * √(Q.card : ℝ) := by ring

end Mass

section Res

variable {a : Fin 3 → ℝ} (ha : ∀ j, |a j| ≤ 2) (i : Fin 3)

include hω hcov in
lemma lat_corrY' : lat (corrY' sol E J α R a i k) ω =
    (fun x j => blat sol E J N ω (lat (iterF sol E J α R (uF i) (k + 1)) ω) x (some j)) - fun _ j => a j := by
  funext x j
  simp only [lat, corrY', Pi.sub_apply]
  rw [statApply_shift hω hcov]
  rfl

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk in
lemma nrm_blat_le {s : ℕ} (hs : s ≤ 4 * R + 2) :
    nrm (enl Q s) (blat sol E J N ω (lat (iterF sol E J α R (uF i) (k + 1)) ω)) ≤
      2 * (1 / (1 - qrate α c)) * (6 * √(Q.card : ℝ)) := by
  have h1q : 0 < 1 - qrate α c := by linarith
  refine (nrm_local_le hasRange_blat (l2_blat hω) _ _).trans ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((nrm_iterF_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq i (k + 1) _).trans ?_)
    (by norm_num)
  exact mul_le_mul_of_nonneg_left (six_le hQ hk (by nlinarith) (enl3 Q s N _)) (by positivity)

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk ha in
lemma nrm_y_le {s : ℕ} (hs : s ≤ 4 * R + 2) :
    nrm (enl Q s) (lat (corrY' sol E J α R a i k) ω) ≤ (2 * (1 / (1 - qrate α c)) + 4) * (6 * √(Q.card : ℝ)) := by
  rw [lat_corrY' hω hcov, add_mul]
  refine (nrm_sub_le _ _ _).trans (add_le_add ?_ ?_)
  · refine le_trans (nrm_le_of_pt_le fun x => ?_) (nrm_blat_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk i hs)
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · refine (nrm_le_of_pt (b := 4) (by norm_num) fun x => ?_).trans
      (mul_le_mul_of_nonneg_left (six_le hQ hk (by nlinarith) subset_rfl) (by norm_num))
    have h : ∀ j, a j ^ 2 ≤ 2 ^ 2 := fun j => sq_le_of_abs_le (ha j)
    simp only [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk ha in
/-- `‖Y_i‖_{2,Q} ≤ 6(6K + 8)`. -/
lemma rms_Y : boxRms Q (fun x => corrRes sol E J α R a i k (inputShift x ω)) ≤
    6 * (6 * (1 / (1 - qrate α c)) + 8) := by
  refine boxRms_le (nonempty_of_box hQ) ?_
  set P := lat (iterF sol E J α R (uF i) (k + 1)) ω
  have hn : ∀ x, corrRes sol E J α R a i k (inputShift x ω) none = blat sol E J N ω P x none := fun x => by
    rw [← statApply_shift hω hcov]
    exact sub_zero _
  have hs : ∀ x j, corrRes sol E J α R a i k (inputShift x ω) (some j) =
      opRes R (lat (corrY' sol E J α R a i k) ω) x j := fun x j => lat_corrRes_some h0R α a i k x j
  have h1 : nrm Q (fun x => corrRes sol E J α R a i k (inputShift x ω)) ≤
      nrm Q (opRes R (lat (corrY' sol E J α R a i k) ω)) + nrm Q (blat sol E J N ω P) := by
    refine nrm_le_add_of_pt fun x => ?_
    rw [Fintype.sum_option, Fintype.sum_option, hn]
    simp only [hs]
    nlinarith [sq_nonneg (blat sol E J N ω P x none), Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg (blat sol E J N ω P x (some j))]
  have h2 := (nrm_local_le (hasRange_opRes hdeg) (l2_opRes hR h0R hpoly) Q (lat (corrY' sol E J α R a i k) ω)).trans
    (mul_le_mul_of_nonneg_left (nrm_y_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk ha i le_rfl) (Real.sqrt_nonneg _))
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  have h3 := (nrm_mono (self_subset_enl Q 0) P).trans (nrm_mono (enl_mono le_rfl (Nat.zero_le N)) P)
  have h4 := (nrm_mono (self_subset_enl Q 0) (blat sol E J N ω P)).trans
    (nrm_blat_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk i (Nat.zero_le _))
  clear h3
  linarith

include hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk ha in
/-- `R^{-1}‖Σ_i‖_{2,Q} ≤ 12(2K + 4)`. -/
lemma rms_Sig : (R : ℝ)⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => corrSig sol E J α R a i k (inputShift x ω) kl.1 kl.2) ≤
    12 * (2 * (1 / (1 - qrate α c)) + 4) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  refine boxRms_le_div hR0 (nonempty_of_box hQ) ?_
  change nrm Q (fun x (kl : Fin 3 × Fin 3) => fluxTensor R (corrY' sol E J α R a i k) (inputShift x ω) kl.1 kl.2) ≤ _
  rw [lat_fluxTensor]
  refine (nrm_local_le (hasRange_opFlux hdeg) (l2_opFlux hR h0R hpoly) Q _).trans ?_
  rw [sqrt_four_R2]
  have h := nrm_y_le hω hcov hα0 hα1 hR h0R hpoly hdeg hq hQ hk ha i (s := 4 * R + 1) (by omega)
  calc 2 * (R : ℝ) * nrm (enl Q (4 * R + 1)) (lat (corrY' sol E J α R a i k) ω)
      ≤ 2 * R * ((2 * (1 / (1 - qrate α c)) + 4) * (6 * √(Q.card : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = R * (12 * (2 * (1 / (1 - qrate α c)) + 4)) * √(Q.card : ℝ) := by ring

end Res

end Bounds

end QD.M11Averages
