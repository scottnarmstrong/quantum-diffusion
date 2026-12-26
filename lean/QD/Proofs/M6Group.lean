module

public import QD.Statements.M6.M6Group
public import QD.Statements.M2.M2Ito
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M1.Stability
public import QD.Statements.M6.M6MonotoneClaim
public import QD.Statements.M6.M6PoleLevelClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.Background.ItoFormula
public import QD.Proofs.M6Group.Facts
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.ModDirection

/-!
# Proof of Lemma 10.5: the contribution of one site or bond
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Group

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.M2Ito.Stmt → QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.M6MonotoneClaim.Stmt →
    QD.M6PoleLevelClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.ItoFormula.Stmt → QD.M6Group.Stmt := by
  intro _ hProf _ hMono hPole hStop _ a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨Cpr₀, hCpr₀, hStop1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := hCpr₀.trans hCpr
  have hq40 : (40 : ℝ) ≤ q := le_trans (by norm_num) hq
  obtain ⟨C, c, hC, hc, hStop2⟩ := hStop1 Cpr hCpr
  obtain ⟨Cqs, hCqs, M₀, hStop3⟩ := hStop2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨Cp, hCp, hProf1⟩ := hProf Cpr hCpr1
  obtain ⟨Cqf, hCqf, hProf2, -⟩ := hProf1 q hq40
  obtain ⟨Es, hEs, hexp⟩ := exists_exp_pow_sum_le c (q + 1) hc
  set N : ℝ := 2 * Real.exp (√2 / Cpr) with hN
  have hN0 : 0 ≤ N := by positivity
  set Ki : ℝ := C * Es + Cqs * Cqf with hKi
  have hKi0 : 0 ≤ Ki := by positivity
  set K : ℝ := 1 + N + Cp + Cqf + (2 : ℝ) ^ (q + 1) + Cop + Ki + Ki * N ^ 2 with hKdef
  have h2q : (0 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := Real.rpow_nonneg (by norm_num) _
  have hKiN : 0 ≤ Ki * N ^ 2 := by positivity
  have hCop0 : 0 ≤ Cop := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKN : N ≤ K := by linarith
  have hKp : Cp ≤ K := by linarith
  have hKq : Cqf ≤ K := by linarith
  have hKf : (2 : ℝ) ^ (q + 1) ≤ K := by linarith
  have hKC : Cop ≤ K := by linarith
  have hKI : Ki ≤ K := by linarith
  have hKJ : Ki * N ^ 2 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨48 * K ^ 21, by positivity, max M₀ 1, fun M hM n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1 hs2 hheight
    H' hH' hR g => ?_⟩
  intro S z m hbranch hstop G τ h f p G₂ hG₂ bA x y dirs x₀
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
  have hM0r : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have W : Walk S bA := walk_facts cd hcd0 hdeg bA
  -- the length
  have hτ : 0 ≤ τ := sub_nonneg.mpr hs1
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · rw [h]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; norm_num
    · exact h.2
  have hsum0 : 0 < τ + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · have := hs2 h.symm
      change 0 < 1 - s + η
      linarith
  have hh : h = (τ + η) ^ (-(1 / 2 : ℝ)) := rfl
  have hh0 : 0 < h := Real.rpow_pos_of_pos hsum0 _
  have hh2 : h ^ 2 = (τ + η)⁻¹ := by
    rw [hh, ← Real.rpow_mul_natCast hsum0.le, ← Real.rpow_neg_one]
    norm_num
  have hhlow : 1 / √2 ≤ h := by
    have h2 : τ + η ≤ 2 := by
      change 1 - s + η ≤ 2
      linarith
    rw [hh, Real.rpow_neg hsum0.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hsum0) (Real.sqrt_le_sqrt h2)
  have hτh : τ * h ^ 2 ≤ 1 := by
    rw [hh2, ← div_eq_mul_inv, div_le_one hsum0]
    linarith
  have ht0 : 0 < √h := Real.sqrt_pos.mpr hh0
  -- the profile
  have Env0 : Env (fun u v : Λ => profile Cpr q h u.1 v.1) bA.site K (√h) τ := by
    refine env_facts hCpr1 hq hhlow hτ hτh hK1 hKN hKp hKq hKf hCqf.le hMono (fun Λ' x => ?_) (fun Λ' x y => ?_) _
    · exact ((hProf2 Λ' h hhlow).1 x).2.2
    · have h1 := (hProf2 Λ' h hhlow).2.1 x y
      exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
  have hpsq : ∀ u v : Λ, f u v = p u v ^ 2 := by
    intro u v
    have hbase : 0 < 1 + (supDist u.1 v.1 : ℝ) / (Cpr * q * h) := by
      have : 0 < Cpr * q * h := by
        have : 0 < Cpr := by linarith
        have : 0 < q := by linarith
        positivity
      positivity
    change M6.sqProfile Cpr q h u.1 v.1 = profile Cpr q h u.1 v.1 ^ 2
    unfold M6.sqProfile profile
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast hbase.le]
    congr 1
    · rw [← Real.rpow_neg_one]
      norm_num
    · congr 1
      push_cast
      ring
  -- the resolvent
  have hTS := hStop3 M (le_trans (le_max_left _ _) hM) n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1 hs2
    hheight H' hH' hR g hbranch hstop
  obtain ⟨-, -, -, -, -, -, -, hI, -, -⟩ := hTS
  have hblock : ∀ u v : Λ, ‖block G u v‖ ≤ Cop * p u v := by
    intro u v
    have hp : 0 < p u v := Env0.pos u v
    obtain ⟨lam, hlam⟩ := ((hPole M hM0 Cop hCop).1 (p u v)⁻¹ (block G u v) (inv_pos.mpr hp)).1.exists
    have hlam' : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G u v) lam := hlam
    have hle : lam ≤ Cop := hstop.2.2.2.2.2.2.2 u v lam hlam'
    exact (hPole M hM0 Cop hCop).2.2 Λ Cpr q h (by linarith) (by linarith) hh0 G u v lam hlam' hle
  -- the kernels
  have hf0 : ∀ u v : Λ, 0 ≤ f u v := fun u v => by rw [hpsq]; exact sq_nonneg _
  have hker : ∀ u : Λ, ∑ v, ‖traceSolve S s G u v‖ * p v bA.site ^ 2 ≤ Ki * p u bA.site ^ 2 := by
    intro u
    have h1 : ∀ v : Λ, ‖traceSolve S s G u v‖ * f v bA.site ≤
        C * (Real.exp (-c * (supDist u.1 v.1 : ℝ)) * (1 + (supDist u.1 v.1 : ℝ)) ^ (q + 1)) * f u bA.site +
          Cqs * τ * (f u v * f v bA.site) := by
      intro v
      have hM49 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM0) (by norm_num)
      have h2 : ‖traceSolve S s G u v‖ ≤ C * Real.exp (-c * (supDist u.1 v.1 : ℝ)) + Cqs * τ * f u v := by
        refine (hI u v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hf0 u v)))
        exact mul_le_of_le_one_right (mul_nonneg hCqs.le hτ) hM49
      refine (mul_le_mul_of_nonneg_right h2 (hf0 _ _)).trans ?_
      have h3 : f v bA.site ≤ (1 + (supDist u.1 v.1 : ℝ)) ^ (q + 1) * f u bA.site :=
        sqProfile_ratio hCpr1 hq hhlow u.1 v.1 bA.site.1
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC.le (Real.exp_pos (-c * (supDist u.1 v.1 : ℝ))).le)
      linarith
    have h2 : ∑ v : Λ, f u v * f v bA.site ≤ Cqf * (h ^ 2 * f u bA.site) := by
      have h3 := ((hProf2 Λ h hhlow).2.1 u.1 bA.site.1).1
      rw [Finset.sum_coe_sort Λ fun v => M6.sqProfile Cpr q h u.1 v * M6.sqProfile Cpr q h v bA.site.1]
      exact h3.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCqf.le)
    simp only [← hpsq]
    refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp Λ u) hC.le) (hf0 u bA.site)
    have h6 : Cqs * τ * ∑ v : Λ, f u v * f v bA.site ≤ Cqs * Cqf * f u bA.site := by
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hCqs.le hτ)).trans ?_
      have e : Cqs * τ * (Cqf * (h ^ 2 * f u bA.site)) = (τ * h ^ 2) * (Cqs * Cqf * f u bA.site) := by ring
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hCqs.le hCqf.le) (hf0 _ _)) hτh
    refine (add_le_add h5 h6).trans_eq ?_
    rw [hKi]
    ring
  have hjker : ∀ u : Λ, ∑ v, ‖(cplx S * traceSolve S s G) u v‖ * p v bA.site ^ 2 ≤
      Ki * N ^ 2 * p u bA.site ^ 2 := by
    intro u
    have h1 : ∀ v : Λ, ‖(cplx S * traceSolve S s G) u v‖ ≤ ∑ w, S u w * ‖traceSolve S s G w v‖ := by
      intro v
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun w _ => ?_)
      rw [norm_mul]
      change ‖((S u w : ℝ) : ℂ)‖ * _ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (W.nn u w)]
    have h2 : ∀ w : Λ, S u w * (Ki * p w bA.site ^ 2) ≤ S u w * (Ki * N ^ 2 * p u bA.site ^ 2) := by
      intro w
      by_cases h0 : S u w = 0
      · simp [h0]
      have hd : supDist w.1 u.1 ≤ 1 := by
        rw [Lib.SupDist.supDist_comm]
        exact Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero u w h0
      have h3 : p w bA.site ≤ N * p u bA.site :=
        (((hMono Cpr hCpr1).2.1 q h (le_trans (by norm_num) hq) hhlow) w.1 u.1 bA.site.1 hd).2.2.1
      refine mul_le_mul_of_nonneg_left ?_ (W.nn u w)
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Env0.pos _ _).le h3 2) hKi0
    refine (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h1 v) (sq_nonneg _)).trans ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc (S u _), ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun w _ =>
      (mul_le_mul_of_nonneg_left (hker w) (W.nn u w)).trans (h2 w)).trans_eq ?_
    rw [← Finset.sum_mul]
    change (∑ i, walkMatrix cd Λ u i) * _ = _
    rw [Lib.Walk.walkMatrix_row_sum, one_mul]
  have R : Res S bA s (fun u v : Λ => profile Cpr q h u.1 v.1) K G := by
    refine ⟨fun u v => (hblock u v).trans (mul_le_mul_of_nonneg_right hKC (Env0.pos _ _).le),
      fun u => (hker u).trans (mul_le_mul_of_nonneg_right hKI (sq_nonneg _)),
      fun u => (hjker u).trans (mul_le_mul_of_nonneg_right hKJ (sq_nonneg _))⟩
  have R2 : Res S bA s (fun u v : Λ => profile Cpr q h u.1 v.1) K G₂ := by
    rcases hG₂ with h2 | h2
    · rw [h2]; exact R
    rw [h2]
    have hI' : traceSolve S s Gᴴ = (traceSolve S s G).map star := Lib.traceSolve_conjTranspose S s G
    have hJ' : cplx S * traceSolve S s Gᴴ = (cplx S * traceSolve S s G).map star := by
      rw [hI', Lib.map_star_mul, Lib.map_star_cplx]
    refine ⟨fun u v => ?_, fun u => ?_, fun u => ?_⟩
    · have e : block Gᴴ u v = (block G v u)ᴴ := rfl
      rw [e, Matrix.l2_opNorm_conjTranspose, Env0.symm u v]
      exact R.blk v u
    · simp only [hI', Matrix.map_apply, norm_star]
      exact R.ker u
    · simp only [hJ', Matrix.map_apply, norm_star]
      exact R.jker u
  -- assembly
  have hτs : 1 - s = τ := rfl
  have hdirs : ∀ F : CubeDirection Λ M → ℂ, √(∑ ι ∈ dirs, ‖F ι‖ ^ 2) = vn bA (fun ι : Dir M bA => F ι.1) := by
    intro F
    rw [vn, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_subtype _ (fun ι => by simp [dirs]) _
  have hMh : (M : ℝ) * √h ≠ 0 := (mul_pos hM0r ht0).ne'
  have hx := Env0.p0 x bA.site
  have hy := Env0.p0 y bA.site
  have hxy := Env0.p0 x y
  have c21 : ∀ k : ℕ, k ≤ 21 → K ^ k ≤ K ^ 21 := fun k hk => Env0.pow_le hk
  clear_value K
  refine ⟨?_, ?_, ?_⟩
  · rw [hdirs, hpsq]
    change _ ≤ 48 * K ^ 21 * (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2
    have h1 := vn_xi_le Env0 W hM0 R x
    have h2 := mul_le_mul_of_nonneg_left (norm_rootTraceDrift_le Env0 W hM0 R hτs x)
      (mul_pos hM0r ht0).le
    have e : (M : ℝ) * √h * (8 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * (√h)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2) =
        8 * K ^ 17 * (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2 := by
      field_simp
    rw [e] at h2
    refine (add_le_add h1 h2).trans ?_
    have a5 := mul_le_mul_of_nonneg_right (c21 5 (by norm_num))
      (show 0 ≤ (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2 by positivity)
    have a17 := mul_le_mul_of_nonneg_right (c21 17 (by norm_num))
      (show 0 ≤ (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2 by positivity)
    have a0 : 0 ≤ K ^ 21 * ((M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 ^ 2) := by positivity
    linarith
  · rw [hdirs]
    change _ ≤ 48 * K ^ 21 * (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 * profile Cpr q h y.1 bA.site.1 *
      profile Cpr q h x.1 y.1
    set Z : ℝ := (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 * profile Cpr q h y.1 bA.site.1 *
      profile Cpr q h x.1 y.1 with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have h1 : vn bA (fun ι : Dir M bA => pairNoise S s G G₂ ι.1 x y) ≤ 8 * K ^ 9 * Z :=
      (noise_le Env0 W hM0 R R2 hτs x y).trans_eq (by rw [hZ]; ring)
    have h2 : (M : ℝ) * √h * ‖pairRootDrift S s G G₂ bA x y‖ ≤ 40 * K ^ 21 * Z := by
      refine (mul_le_mul_of_nonneg_left (norm_pairRootDrift_le Env0 W hM0 R R2 hτs x y)
        (mul_pos hM0r ht0).le).trans_eq ?_
      rw [hZ]
      field_simp
    have a9 := mul_le_mul_of_nonneg_right (c21 9 (by norm_num)) hZ0
    have a0 : 0 ≤ K ^ 21 * Z := by positivity
    have e : 48 * K ^ 21 * (M : ℝ)⁻¹ * profile Cpr q h x.1 bA.site.1 * profile Cpr q h y.1 bA.site.1 *
        profile Cpr q h x.1 y.1 = 48 * K ^ 21 * Z := by rw [hZ]; ring
    rw [e]
    linarith
  · change ‖block (rootDrift S s G bA) x y‖ ≤ 48 * K ^ 21 * (M : ℝ) ^ (-2 : ℝ) * h ^ (-(1 / 2) : ℝ) *
      profile Cpr q h x.1 bA.site.1 * profile Cpr q h y.1 bA.site.1
    have eM : (M : ℝ) ^ (-2 : ℝ) = (M : ℝ)⁻¹ ^ 2 := by
      rw [Real.rpow_neg hM0r.le, inv_pow]
      norm_num
    have eh : h ^ (-(1 / 2) : ℝ) = (√h)⁻¹ := by
      rw [Real.rpow_neg hh0.le, ← Real.sqrt_eq_rpow]
    rw [eM, eh]
    refine (norm_rootDrift_le Env0 W hM0 R hτs x y).trans ?_
    have h20 : 16 * K ^ 20 ≤ 48 * K ^ 21 := by
      have := c21 20 (by norm_num)
      have : 0 ≤ K ^ 21 := by positivity
      linarith
    gcongr

end QD.M6Group
