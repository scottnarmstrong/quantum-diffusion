module

public import QD.Proofs.M6Rows.Omega
public import QD.Proofs.M6Rows.Moment
public import QD.Lib.Walk
public import QD.Lib.ContinuationInverses

/-!
# Lemma 10.11: the deterministic facts on `[0, s]`

`walk_rows`: the walk matrix is stochastic, local and of norm at most one. `mk_common`: the facts `Common` of the walk, the
reference kernel (`M6RefboundClaim`, Lemma 5.6) and the profiles ((10.5) at the order `q`, and at the order `q - 1`
for the moment (10.44), proof of Lemma 10.11).
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Rows

open QD.Lib.Walk

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The walk matrix under (C3): rows of total mass one, local, of norm at most one. -/
lemma walk_rows {cd : Cond} (h0 : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) :
    (∀ y, ∑ w, ‖cplx (walkMatrix cd Λ) y w‖ ≤ 1) ∧ (∀ u, ∑ y, cplx (walkMatrix cd Λ) u y = 1) ∧
      ‖cplx (walkMatrix cd Λ)‖ ≤ 1 ∧ (∀ u y : Λ, cplx (walkMatrix cd Λ) u y ≠ 0 → supDist u.1 y.1 ≤ 1) ∧
      ∀ c : ℂ, cplx (walkMatrix cd Λ) *ᵥ (fun _ => c) = fun _ => c := by
  have hn : ∀ y w, ‖cplx (walkMatrix cd Λ) y w‖ = walkMatrix cd Λ y w := fun y w => by
    simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (walkMatrix_nonneg h0 hdeg y w)]
  have hs : ∀ u, ∑ y, cplx (walkMatrix cd Λ) u y = 1 := fun u => by
    simp only [cplx, Matrix.map_apply]
    rw [← Complex.ofReal_sum, walkMatrix_row_sum, Complex.ofReal_one]
  refine ⟨fun y => by simp only [hn, walkMatrix_row_sum, le_refl], hs, (walkMatrix_facts h0 hdeg).choose_spec.2.2.1,
    fun u y h => supDist_le_one_of_walkMatrix_ne_zero (cf := cd) u y fun h' => h ?_, fun c => ?_⟩
  · simp [cplx, h']
  · funext u
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_mul, hs, one_mul]

lemma hgt_ge {u η : ℝ} (hη1 : η ≤ 1) (hu : 0 ≤ u) (hτ : 0 < 1 - u + η) : 1 / √2 ≤ heightLength (1 - u) η := by
  unfold heightLength
  rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ (Real.sqrt_pos.2 hτ) (Real.sqrt_le_sqrt (by linarith))

variable {cd : Cond} {η s Cpr q Cf' A₁ E : ℝ} {m : ℂ} {k : Consts}

/-- The facts `Common` on `[0, s]`. -/
lemma mk_common (h0 : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hA₁ : A₁ < 2) (hE : |E| ≤ A₁)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
    (hc₀ : k.c₀ = √((4 - A₁ ^ 2) / 64)) (hc₀0 : 0 < k.c₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < 1 - s + η)
    (hCpr : 1 ≤ Cpr) (hq : 41 ≤ q)
    (hRef : ∀ u ∈ Icc 0 s, IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx (walkMatrix cd Λ)) ∧
      ∀ x y : Λ, (walkKernel (walkMatrix cd Λ) u m (conj m) x y).im = 0 ∧
        0 ≤ (walkKernel (walkMatrix cd Λ) u m (conj m) x y).re ∧
        (walkKernel (walkMatrix cd Λ) u m (conj m) x y).re ≤
          k.CK * M6.sqProfile Cpr q (heightLength (1 - u) η) x.1 y.1)
    (hOsc : ∀ x y : Λ, √(∑ w, ‖walkKernel (walkMatrix cd Λ) s m (conj m) x w -
        walkKernel (walkMatrix cd Λ) s m (conj m) y w‖ ^ 2) ≤
      k.Cosc * √(heightLength (1 - s) η) *
        min 1 (((1 + (supDist x.1 y.1 : ℝ)) / heightLength (1 - s) η) ^ k.ϑ))
    (hProf : ∀ h, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ≤ k.Cf * h ^ 2 ∧
      ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ^ 2 ≤ k.Cf * h)
    (hProf' : ∀ h, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile (Cpr * q / (q - 1)) (q - 1) h x y ≤ Cf' * h ^ 2)
    (hCf' : 0 ≤ Cf') (hCm : k.Cm = (Cpr * q) ^ k.ϑ * Cf') (hCpos : 0 ≤ k.Cpos) (hCK : 0 ≤ k.CK) (hCf : 0 ≤ k.Cf)
    (hCc : 0 ≤ k.Cc) (hCosc : 0 ≤ k.Cosc) (hϑ0 : 0 ≤ k.ϑ) (hϑ1 : k.ϑ ≤ 1) :
    Common (walkMatrix cd Λ) η m k s (fun u p w => M6.sqProfile Cpr q (heightLength (1 - u) η) p.1 w.1) := by
  obtain ⟨hsrow, hssum, hsn, hsloc, hsc⟩ := walk_rows (Λ := Λ) h0 hdeg
  obtain ⟨hm1, hm2, hmc, himm, hm0, hlam⟩ := msc_pack hA₁ hE hη0 hη1 hm
  have hτu : ∀ u ∈ Icc 0 s, 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  have hge : ∀ u ∈ Icc 0 s, 1 / √2 ≤ heightLength (1 - u) η := fun u hu => hgt_ge hη1 hu.1 (hτu u hu)
  refine ⟨hsrow, hssum, hsn, hsloc, hsc, hη0, hs0, hs1, hτ, himm, hc₀ ▸ hmc,
    (Complex.im_le_norm m).trans hm1, hlam, fun u hu => (hRef u hu).1, fun u hu p w => ?_, fun u hu => ?_, hOsc,
    fun u hu p => ?_, fun u hu p => ?_, fun u hu p => ?_, hCpos, hCK, hCf, hCc, hCosc, ?_, hc₀0, hϑ0, hϑ1⟩
  · obtain ⟨h1, h2, h3⟩ := (hRef u hu).2 p w
    rw [norm_eq_re h1 h2]
    exact h3
  · have h := QD.Lib.ContinuationInverses.norm_walkKernel_le hsn hu.1 (hτu u hu) hη0 hm2
      (by rwa [Complex.norm_conj]) hm0 ((map_ne_zero _).2 hm0)
    rwa [QD.Lib.BlockRun.heightLength_sq (hτu u hu)]
  · rw [Finset.sum_coe_sort Λ (fun w => M6.sqProfile Cpr q (heightLength (1 - u) η) p.1 w)]
    exact (hProf _ (hge u hu) p.1).1
  · rw [Finset.sum_coe_sort Λ (fun w => M6.sqProfile Cpr q (heightLength (1 - u) η) p.1 w ^ 2)]
    exact (hProf _ (hge u hu) p.1).2
  · have hh := hge u hu
    have hh0 : 0 < heightLength (1 - u) η := lt_of_lt_of_le (by positivity) hh
    have hL : 1 ≤ Cpr * q * heightLength (1 - u) η := by
      have h2 : (1 : ℝ) / √2 ≥ 1 / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num), Real.sqrt_eq_iff_mul_self_eq_of_pos
          (show (0 : ℝ) < 2 by norm_num) |>.2 (by norm_num : (2 : ℝ) * 2 = 4)]
      nlinarith [mul_le_mul hCpr (show (41 : ℝ) ≤ q from hq) (by norm_num) (by linarith)]
    have hb := fun w : Λ => sqProfile_mul_rpow_le (ϑ := k.ϑ) hL (by linarith) hϑ0 hϑ1 p.1 w.1
    refine (Finset.sum_le_sum fun w _ => hb w).trans ?_
    rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun w => M6.sqProfile (Cpr * q / (q - 1)) (q - 1)
      (heightLength (1 - u) η) p.1 w), hCm, Real.mul_rpow (by positivity) hh0.le]
    have h1 := hProf' _ hh p.1
    have h2 : 0 ≤ (Cpr * q) ^ k.ϑ * heightLength (1 - u) η ^ k.ϑ := by positivity
    calc (Cpr * q) ^ k.ϑ * heightLength (1 - u) η ^ k.ϑ * ∑ y ∈ Λ, M6.sqProfile (Cpr * q / (q - 1)) (q - 1)
          (heightLength (1 - u) η) p.1 y ≤ (Cpr * q) ^ k.ϑ * heightLength (1 - u) η ^ k.ϑ *
          (Cf' * heightLength (1 - u) η ^ 2) := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  · rw [hCm]
    have : 0 ≤ Cpr * q := by nlinarith
    positivity

end QD.M6Rows
