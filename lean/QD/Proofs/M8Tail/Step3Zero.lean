module

public import QD.Proofs.M8Tail.Step3Prof
public import QD.Proofs.M8Tail.Step2CaseNum
public import QD.Proofs.M8Tail.Step2
public import QD.Proofs.M8Tail.Step2Hyp
public import QD.Proofs.M8Tail.LiveBounds
public import QD.Proofs.M8Tail.LiveData
public import QD.Lib.M8Path
public import QD.Lib.SupDist
public import QD.Lib.M8Shared

/-!
# The second clause of `DetTail`: the initial data (proof of Lemma 13.9)

"Its row mass outside `r'/2` is at most `C_{q_in}R²(1 + r'/ℓ_in)^{2-q_in}` by summing the profile squared."

At the left side of `s₀` the data are those of `Ĥ_{s₀}` (`comparisonPathLeft_startTime`), whose blocks satisfy the profile
bound of `InitialEstimate` (`‖G_{xy}‖ ≤ Rp(x, y)`, order `q_in`, length `ℓ_in`). Far from the row the entries of `X⁺` are at
most `R²(1 + ρ/(C_pr q_in ℓ_in))^{-q_in}` (`profile_sq_far_le`), and the number of sites is `≤ ℓ_in^{C_vol}`:
* `far_mass_le_card`: the far mass of `orient tr X` is at most `|Λ|c` when the far entries are at most `c`;
* `zero_num`: `|Λ|R²(1 + ρ/K)^{-q} ≤ ℓ_in^{-3·10^{-8}}` for `ρ ≥ ℓ_in L/2`, `K = C_pr qℓ_in`, from `zero_large`;
* `zero_large`: the condition on a large `ℓ_in` (`q·10^{-8} > C_vol + 1 + 3·10^{-8}` holds by `M8.Orders`);
* **`zero_case`**: the second clause of `DetTail` along one path.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The far mass of `orient tr X` is at most `|Λ|c` when `‖X_{xy}‖ ≤ c` for `|x - y|_∞ > r`. -/
lemma far_mass_le_card (X : Matrix Λ Λ ℂ) {r : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x y : Λ, r < supDist x.1 y.1 → ‖X x y‖ ≤ c) (tr : Bool) (y : Λ) :
    wMass (orient tr X) (fun _ => 1) y (farSet y.1 r) ≤ Fintype.card Λ * c := by
  have hc' : ∀ x ∈ (farSet y.1 r : Finset Λ), (orient tr X y x).re * 1 ≤ c := fun x hx => by
    rw [mem_farSet] at hx
    rw [mul_one]
    refine (Complex.re_le_norm _).trans ?_
    cases tr with
    | false => exact hc y x (by rwa [QD.Lib.SupDist.supDist_comm])
    | true => exact hc x y hx
  calc wMass (orient tr X) (fun _ => 1) y (farSet y.1 r) ≤ ∑ _x ∈ (farSet y.1 r : Finset Λ), c :=
        Finset.sum_le_sum hc'
    _ = (farSet y.1 r : Finset Λ).card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card Λ * c := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hc0

/-- The condition on a large `ℓ_in` for the initial data. -/
lemma zero_large (Cvol Cpr q : ℝ) : ∀ᶠ ℓ : ℝ in Filter.atTop, Cvol + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < q * (10 : ℝ) ^ (-8 : ℤ) →
    (2 * Cpr * q) ^ q * (ℓ ^ Cvol * ℓ) ≤ ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  by_cases hc : Cvol + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < q * (10 : ℝ) ^ (-8 : ℤ)
  · have hc' : 0 < q * (10 : ℝ) ^ (-8 : ℤ) - 3 * (10 : ℝ) ^ (-8 : ℤ) - Cvol - 1 := by linarith
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hc').eventually_ge_atTop ((2 * Cpr * q) ^ q)] with ℓ h1 h2 _
    have hℓ0 : 0 < ℓ := by linarith
    have e : ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) =
        ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ) - 3 * (10 : ℝ) ^ (-8 : ℤ) - Cvol - 1) * (ℓ ^ Cvol * ℓ) := by
      rw [← Real.rpow_add hℓ0, ← Real.rpow_add_one hℓ0.ne', ← Real.rpow_add hℓ0]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · exact Filter.Eventually.of_forall fun _ h => absurd h hc

/-- `|Λ|R²(1 + ρ/K)^{-q} ≤ ℓ_in^{-3·10^{-8}}` for `ρ ≥ ℓ_in L/2`, `K = C_pr qℓ_in`. -/
lemma zero_num {ℓ Cpr q Cvol N R : ℝ} {ρ : ℕ} (hℓ : 1 ≤ ℓ) (hC : 0 < Cpr) (hq : 0 < q)
    (hρ : ℓ * ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) / 2 ≤ ρ) (hN : N ≤ ℓ ^ Cvol) (hR : R ^ 2 ≤ ℓ)
    (hbig : (2 * Cpr * q) ^ q * (ℓ ^ Cvol * ℓ) ≤ ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) :
    N * (R ^ 2 * (1 + ρ / (Cpr * q * ℓ)) ^ (-q)) ≤ ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  have hℓ0 : 0 < ℓ := by linarith
  set L := ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hℓ0 _
  have hK : 0 < Cpr * q * ℓ := by positivity
  have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le (by positivity) hρ
  have h1 : (1 + ρ / (Cpr * q * ℓ)) ^ (-q) ≤ (ρ / (Cpr * q * ℓ)) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (ρ / (Cpr * q * ℓ)) ^ (-q) = (Cpr * q * ℓ / ρ) ^ q := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have h3 : Cpr * q * ℓ / ρ ≤ 2 * Cpr * q / L := by
    rw [div_le_div_iff₀ hρ0 hL0]
    have := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 2 * Cpr * q)
    nlinarith
  have h4 : (Cpr * q * ℓ / ρ) ^ q ≤ (2 * Cpr * q) ^ q / ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) := by
    refine (Real.rpow_le_rpow (by positivity) h3 hq.le).trans_eq ?_
    rw [Real.div_rpow (by positivity) hL0.le, hL, ← Real.rpow_mul hℓ0.le, mul_comm ((10 : ℝ) ^ (-8 : ℤ))]
  have hP : 0 < ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) := Real.rpow_pos_of_pos hℓ0 _
  have h5 : N * R ^ 2 ≤ ℓ ^ Cvol * ℓ := mul_le_mul hN hR (sq_nonneg _) (by positivity)
  have h6 : N * (R ^ 2 * (1 + ρ / (Cpr * q * ℓ)) ^ (-q)) ≤
      (ℓ ^ Cvol * ℓ) * ((2 * Cpr * q) ^ q / ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ))) := by
    rw [← mul_assoc]
    exact mul_le_mul h5 ((h1.trans_eq h2).trans h4) (Real.rpow_nonneg (by positivity) _) (by positivity)
  calc N * (R ^ 2 * (1 + ρ / (Cpr * q * ℓ)) ^ (-q))
        ≤ (ℓ ^ Cvol * ℓ) * ((2 * Cpr * q) ^ q / ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ))) := h6
    _ = (2 * Cpr * q) ^ q * (ℓ ^ Cvol * ℓ) / ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) := by ring
    _ ≤ ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
      rw [div_le_iff₀ hP]
      linarith

/-- **The second clause of `DetTail` along one path** (proof of Lemma 13.9): the far row mass of the initial data `X⁺` at
the
left side of `s₀`. -/
theorem zero_case {M : ℕ} (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (𝒢 : Finpartition Λ) {Cpr qin μ₀ μ E ℓ ℓin Cvol : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hHhat : ∀ u, (Hhat u).IsHermitian)
    (hC : 0 < Cpr) (hq : 0 < qin) (hℓ2 : 2 ≤ ℓin) (hℓ : ℓin ≤ ℓ) (hcard : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol)
    (hR : M8.radius ℓin ^ 2 ≤ ℓin)
    (hbig : (2 * Cpr * qin) ^ qin * (ℓin ^ Cvol * ℓin) ≤
      ℓin ^ (qin * (10 : ℝ) ^ (-8 : ℤ)) * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    {j : ℕ} (tr : Bool) (y : Λ) (hj : j ≤ M8.jFin ℓ ℓin)
    (hreach : M8.IsReachedLeft (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
      (M8.startTime ℓin))
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) g) :
    (heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin))
          (walkMatrix cf Λ) (M8.startTime ℓin) (M8.param E ℓ j) g)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
            (M8.startTime ℓin) (M8.param E ℓ j) g)ᴴ)) (fun _ => 1) y
          (farSet y.1 ⌊heightLength (1 - M8.startTime ℓin) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))⌋₊) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  have hℓ0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓin := by linarith
  have hs₀ : M8.startTime ℓin = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hp : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hs₀0 : 0 ≤ M8.startTime ℓin := by
    rw [hs₀]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs₀1 : M8.startTime ℓin < 1 := by rw [hs₀]; linarith
  rw [QD.Lib.M8Path.comparisonPathLeft_startTime hℓ1 hℓ] at hg ⊢
  obtain rfl : g = g₀ j :=
    QD.Lib.UpperUniqueHermitian.upperSolution_unique hM (hHhat _) hcf hdeg hs₀0 hs₀1.le hg (hreach.2.1 j hj)
  have hprof := (initial_clauses hM hcf hdeg (hHhat _) hs₀0 hs₀1.le hreach.1 hreach.2.1 hj).1.2.2
  set ρ := ⌊heightLength (1 - M8.startTime ℓin) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))⌋₊ with hρd
  have hK : 0 < Cpr * qin * ℓin := by positivity
  have hR0 : 0 ≤ M8.radius ℓin := Real.rpow_nonneg hℓ0.le _
  have hfar : ∀ x x' : Λ, ρ < supDist x.1 x'.1 → ‖twoRes (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))ᴴ x x'‖ ≤
        M8.radius ℓin ^ 2 * (1 + ρ / (Cpr * qin * ℓin)) ^ (-qin) := fun x x' h => by
    refine (twoRes_entry_le hM _ x x' (hprof x x')).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (profile_sq_far_le hK hq.le (Nat.cast_nonneg ρ) (by exact_mod_cast h))
      (sq_nonneg _)
  have hL1 : 1 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) := Real.one_le_rpow hℓ1 (by positivity)
  have hρ : ℓin * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) / 2 ≤ ρ := by
    have h1 : ℓin ≤ heightLength (1 - M8.startTime ℓin) 0 := ell_le_heightTilde hℓ0 le_rfl hs₀1
    have h2 := Nat.lt_floor_add_one (heightLength (1 - M8.startTime ℓin) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    rw [← hρd] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    have h4 : 2 ≤ ℓin * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) := by nlinarith
    have h5 : ℓin * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) < ρ + 1 := lt_of_le_of_lt h3 h2
    generalize ℓin * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) = t at h4 h5 ⊢
    generalize (ρ : ℝ) = r at h5 ⊢
    linarith
  have hmass := (far_mass_le_card _ (by positivity) hfar tr y).trans (zero_num hℓ1 hC hq hρ hcard hR hbig)
  have hη : 0 < M8.eta ℓ j := eta_pos (by linarith) j
  have hh : ℓin / 2 ≤ heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) := half_le_height hℓ0 le_rfl hs₀1.le hη (QD.Lib.M8Shared.eta_le hℓ1 hℓ hj)
  have hinv : (heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith)
  calc _ ≤ (heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2)⁻¹ * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ 1 * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = _ := one_mul _

end QD.M8Tail
