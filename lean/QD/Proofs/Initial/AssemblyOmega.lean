module

public import QD.Proofs.Initial.AssemblyBounds
public import QD.Proofs.Initial.UnionNum

/-!
# Proposition 10.3: the first paragraph along one path, and the conditions "for sufficiently large `M`" (proof of
Proposition 10.3)

Along one path: if the strict bounds hold at every live time, the continuity argument makes every time of the range live
(`live_of_strict`, taken here as the hypothesis `hLive`); then at every time of the range the solution exists and
every solution, which is the trace field of the path, satisfies the bounds of the first paragraph (`bounds_of_live`).
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate NNReal

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The first paragraph along one path.** -/
theorem good_path (hMono : QD.M6MonotoneClaim.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) (S : Matrix Λ Λ ℝ)
    {Cpr qp qw CH Cpos Cmom Cop b A Cq C₂ CqT CqR : ℝ} {n : ℕ} {E η : ℝ} (hM : 1 ≤ M)
    (hCpr : 1 ≤ Cpr) (hqp : 1 ≤ qp) (hqpw : qp ≤ qw) (hη : 0 ≤ η) (hCop : 16 < Cop) (hCopq : Cop ≤ Cq) (hCq : 0 ≤ Cq)
    (hCH : CH ≤ C₂) (hCpos : 0 ≤ Cpos) (hCposC : Cpos ≤ C₂) (hCqTq : CqT ≤ Cq)
    (hnR : CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ))
    (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ)
    (hT : ∀ s, PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      ∀ x, ‖gp s x - (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)‖ ≤ CqT * (M : ℝ) ^ (-0.52 : ℝ))
    (hR : ∀ s, PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      ∀ x y, ‖(twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) -
          walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
            (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) x y‖ ≤
        CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr qw (heightLength (1 - s) η) x.1 y.1)
    (hD2 : ∀ s, PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      ∀ i : Fin 3, displacementError (1 - s) η i
        (twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ)
        (walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E))) ≤ (M : ℝ) ^ (-0.47 : ℝ))
    (hstrict : ∀ s, PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      StrictBounds S Cpr qw CH Cpos Cmom Cop s η ⟨E, η⟩ (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) (Hp s)
        (gp s))
    (hLive : (∀ s, PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      StrictBounds S Cpr qw CH Cpos Cmom Cop s η ⟨E, η⟩ (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) (Hp s)
        (gp s)) →
      ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → (η = 0 → (s : ℝ) < 1) → heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n) →
        PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
          (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s)
    (huniq : ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → ∀ g : Λ → ℂ,
      (if 0 < η then IsUpperSolution (Hp s) S s ⟨E, η⟩ g else IsPositiveBranch (Hp s) S s E g) → g = gp s) :
    ∀ s : ℝ≥0, ((s : ℝ) ≤ 1 ∧ (η = 0 → (s : ℝ) < 1) ∧ heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n)) →
      (∃ g, if 0 < η then IsUpperSolution (Hp s) S s ⟨E, η⟩ g else IsPositiveBranch (Hp s) S s E g) ∧
      ∀ g, (if 0 < η then IsUpperSolution (Hp s) S s ⟨E, η⟩ g else IsPositiveBranch (Hp s) S s E g) →
        let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
        let G := shiftedResolvent (Hp s) S s ⟨E, η⟩ g
        let h := heightLength (1 - s) η
        (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr qp h x.1 y.1) ∧
        (∀ x, ‖g x - m‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
        distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) g (fun x => conj (g x))
            (twoRes G Gᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
        matOpNorm (Hp s) ≤ C₂ ∧
        (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr qp h x.1 y.1) ∧
        (∀ x y, ‖(twoRes G G - walkKernel S s m m) x y‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr qp h x.1 y.1) ∧
        (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤
          (M : ℝ) ^ (-0.47 : ℝ)) ∧
        (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
          relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g) (twoRes G Gᴴ) ≤
            ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))) := by
  intro s ⟨hs1, hs2, hs3⟩
  have hL := hLive hstrict s hs1 hs2 hs3
  refine ⟨⟨gp s, (hL s le_rfl).2.2.2.1⟩, fun g hg => ?_⟩
  obtain rfl := huniq s hs1 g hg
  exact bounds_of_live hMono hPL S hM hCpr hqp hqpw hη hCop hCopq hCq hCH hCpos hCposC hCqTq hnR Hp gp s hL
    (hT s hL) (hR s hL) (hD2 s hL)

/-- The two numerical conditions of Steps 1–2 (proof of Proposition 10.3): `4CκC_pos²/q + e < C_pos`
and
`C_ref + e + (1+q)^q (4εR(a+1) + B(2/q)(2C_pr q/a)^q) < C_pos`. -/
lemma step_constants {CP κ Cpos Cref qw Cpr as ε e δ Bc R Kε : ℝ} (hδ : δ = Cpos - Cref)
    (hKε : Kε = (1 + qw) ^ qw * 4 * R * (as + 1)) (hε : ε = δ / 4 / (Kε + 1)) (hCref : 0 ≤ Cref) (hCpos : 0 < Cpos)
    (hδ0 : 0 < δ) (hCP : 0 ≤ CP) (hκ : 0 ≤ κ) (hqw0 : 0 < qw) (hqwF : 8 * CP * κ * Cpos + 1 ≤ qw)
    (has : (1 + qw) ^ qw * Bc * (2 / qw * (2 * Cpr * qw / as) ^ qw) < δ / 4) (he : e < δ / 4) (hKε0 : 0 ≤ Kε) :
    4 * CP * κ * Cpos ^ 2 / qw + e < Cpos ∧
      Cref + (e + (1 + qw) ^ qw * (4 * ε * R * (as + 1) + Bc * (2 / qw * (2 * Cpr * qw / as) ^ qw))) < Cpos := by
  have hδC : δ ≤ Cpos := by rw [hδ]; linarith
  constructor
  · have h1 : 4 * CP * κ * Cpos ^ 2 / qw ≤ Cpos / 2 := by
      rw [div_le_iff₀ hqw0]
      have h2 : Cpos / 2 * (8 * CP * κ * Cpos) ≤ Cpos / 2 * qw :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : 0 ≤ CP * κ * Cpos ^ 2 := by positivity
      nlinarith
    linarith
  · have h1 : (1 + qw) ^ qw * (4 * ε * R * (as + 1)) < δ / 4 := by
      have e1 : (1 + qw) ^ qw * (4 * ε * R * (as + 1)) = Kε * ε := by rw [hKε]; ring
      rw [e1, hε, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    have e2 : (1 + qw) ^ qw * (4 * ε * R * (as + 1) + Bc * (2 / qw * (2 * Cpr * qw / as) ^ qw)) =
        (1 + qw) ^ qw * (4 * ε * R * (as + 1)) + (1 + qw) ^ qw * Bc * (2 / qw * (2 * Cpr * qw / as) ^ qw) := by ring
    rw [e2]
    have : Cref + δ = Cpos := by rw [hδ]; ring
    linarith

/-- `C_R M^{-0.52}(1 + log M) ≤ C_q M^{-0.5}` once `M^{-0.02}(1 + log M) < 1` and `C_R ≤ C_q`. -/
lemma rep_le {CqR Cq : ℝ} {M : ℕ} (hM : 1 ≤ M) (hCqR : 0 ≤ CqR) (hle : CqR ≤ Cq)
    (h : 1 * (M : ℝ) ^ (-0.02 : ℝ) * (1 + Real.log M) < 1) :
    CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have e : (M : ℝ) ^ (-0.52 : ℝ) = (M : ℝ) ^ (-0.02 : ℝ) * (M : ℝ) ^ (-0.5 : ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  have hp := Real.rpow_pos_of_pos hM0 (-0.5 : ℝ)
  rw [one_mul] at h
  calc CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) = CqR * ((M : ℝ) ^ (-0.02 : ℝ) * (1 + Real.log M)) *
      (M : ℝ) ^ (-0.5 : ℝ) := by rw [e]; ring
    _ ≤ CqR * 1 * (M : ℝ) ^ (-0.5 : ℝ) := by gcongr
    _ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) := by rw [mul_one]; gcongr

/-- The conditions on `M` ("for sufficiently large `M`", proof of Proposition 10.3). -/
lemma large_M {CqT CqR CqD CqD' CqRo cT cR cD cD' cRo Cmo Cpo cmo cpo δ D : ℝ} (hCqT : 0 < CqT) (hCqR : 0 < CqR)
    (hCqD : 0 < CqD) (hCqD' : 0 < CqD') (hCqRo : 0 < CqRo) (hcT : 0 < cT) (hcR : 0 < cR) (hcD : 0 < cD)
    (hcD' : 0 < cD') (hcRo : 0 < cRo) (hCmo : 0 < Cmo) (hCpo : 0 < Cpo) (hcmo : 0 < cmo) (hcpo : 0 < cpo)
    (hδ0 : 0 < δ) (hD : 0 < D) :
    ∀ᶠ M : ℕ in atTop,
    CqT * (M : ℝ) ^ (-0.52 : ℝ) < (M : ℝ) ^ (-0.49 : ℝ) ∧
    CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) < (M : ℝ) ^ (-0.49 : ℝ) ∧
    CqD * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M) < (M : ℝ) ^ (-0.49 : ℝ) ∧
    CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) < δ / 4 ∧
    1 * (M : ℝ) ^ (-0.02 : ℝ) * (1 + Real.log M) < 1 ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      8 * ((n : ℝ) + M) ^ CqT * Real.exp (-(cT * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      8 * ((n : ℝ) + M) ^ CqR * Real.exp (-(cR * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      8 * ((n : ℝ) + M) ^ CqD * Real.exp (-(cD * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      8 * ((n : ℝ) + M) ^ CqD' * Real.exp (-(cD' * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      8 * ((n : ℝ) + M) ^ CqRo * Real.exp (-(cRo * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      (8 * 4) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(3 * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      (8 * Cmo) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(cmo * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    (∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      (8 * Cpo) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(cpo * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D)) ∧
    Real.exp (-(cmo * M / (1 + Real.log M))) ≤ Real.exp (-(cmo * (M : ℝ) ^ (0.96 : ℝ))) ∧
    Real.exp (-(cpo * M / (1 + Real.log M))) ≤ Real.exp (-(cpo * (M : ℝ) ^ (0.96 : ℝ))) := by
  filter_upwards [eventually_lt_rpow' CqT (by norm_num : (0.49 : ℝ) < 0.52),
    eventually_lt_rpow CqR (by norm_num : (0.49 : ℝ) < 0.52),
    eventually_lt_rpow CqD (by norm_num : (0.49 : ℝ) < 0.516),
    eventually_mul_rpow_log_lt CqR (by norm_num : (0 : ℝ) < 0.52) (by positivity : 0 < δ / 4),
    eventually_mul_rpow_log_lt 1 (by norm_num : (0 : ℝ) < 0.02) one_pos,
    eventually_prob_le 8 CqT D (by norm_num) hCqT.le hD.le hcT,
    eventually_prob_le 8 CqR D (by norm_num) hCqR.le hD.le hcR,
    eventually_prob_le 8 CqD D (by norm_num) hCqD.le hD.le hcD,
    eventually_prob_le 8 CqD' D (by norm_num) hCqD'.le hD.le hcD',
    eventually_prob_le 8 CqRo D (by norm_num) hCqRo.le hD.le hcRo,
    eventually_prob_le (8 * 4) 6 D (by norm_num) (by norm_num) hD.le (by norm_num : (0 : ℝ) < 3),
    eventually_prob_le (8 * Cmo) 6 D (by positivity) (by norm_num) hD.le hcmo,
    eventually_prob_le (8 * Cpo) 6 D (by positivity) (by norm_num) hD.le hcpo,
    eventually_exp_le cmo hcmo.le, eventually_exp_le cpo hcpo.le] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end QD.Initial
