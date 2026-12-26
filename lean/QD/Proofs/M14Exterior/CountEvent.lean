module

public import QD.Proofs.M14Exterior.Sizes
public import QD.Proofs.M14Exterior.Numerics

/-!
# Lemma 19.6, Steps 1-3 with the parameters

The count parameters of Step 1 (`kStarOf`, `nuStarOf`), the sizes `q₂ = K₁M`,
`r₀`, the thresholds `T₀ = J^{ν_*M}`, `ε₀ = J^{-ν_*M}`, `λ₀ = J^{-ν_*(k_*+3)}`, `τ₁ = J^{-ν_*}`, `τ = J^{-ν_e}` written with
`x = log J`, and `m = ⌊M/8⌋`. Under the numerical conditions, `count_all` holds outside an event of probability `J^{-D}`
(`count_event`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

/-- The bound `(2l+1)³` on the sites of the ball. -/
def ballBound (l : ℕ) : ℕ := (2 * l + 1) ^ 3

/-- The bound `(2l+3)³` on the sites of the shell `𝒮_{l+1}`. -/
def shellBound (l : ℕ) : ℕ := (2 * l + 3) ^ 3

/-- `K₁ = (|𝖢| + |∂⁺𝖢|)³ + |∂⁺𝖢| + 1` with the bounds; `q₂ = K₁M` ("`k_out > (|𝖢| + |∂⁺𝖢|)³ + 2|∂⁺𝖢| + 10`"). -/
def kOne (l : ℕ) : ℕ := (ballBound l + shellBound l) ^ 3 + shellBound l + 1

/-- `k_* = K₁ + 2|𝖢| + 3`. -/
def kStarOf (l : ℕ) : ℕ := kOne l + 2 * ballBound l + 3

/-- The radius of the central cube. -/
def rZero (l : ℕ) : ℕ := l + 1 + ballBound l + shellBound l

/-- `ν_* = ν_e/(32(5 + (k_*+3)|∂⁺𝖢|))`. -/
noncomputable def nuStarOf (l : ℕ) (νe : ℝ) : ℝ := νe / (32 * (5 + ((kStarOf l : ℝ) + 3) * shellBound l))

lemma nuStarOf_pos (l : ℕ) {νe : ℝ} (hνe : 0 < νe) : 0 < nuStarOf l νe := by
  unfold nuStarOf
  positivity

lemma nuStarOf_mul (l : ℕ) (νe : ℝ) : nuStarOf l νe * (5 + ((kStarOf l : ℝ) + 3) * shellBound l) = νe / 32 := by
  unfold nuStarOf
  have : (0 : ℝ) < 5 + ((kStarOf l : ℝ) + 3) * shellBound l := by positivity
  field_simp

/-- The arithmetic of `q₁ = k_*M - 2|𝓑|` and `q₂ = K₁M`. -/
lemma q_facts {o M l : ℕ} (ho : o ≤ ballBound l * M) :
    kOne l * M + 3 * M ≤ kStarOf l * M - 2 * o ∧ kStarOf l * M - 2 * o ≤ kStarOf l * M := by
  have e : kStarOf l * M = kOne l * M + 2 * (ballBound l * M) + 3 * M := by unfold kStarOf; ring
  omega

lemma lam_cond {o M l : ℕ} (ho : o ≤ ballBound l * M) :
    kStarOf l * M - 2 * o + 3 * M ≤ (kStarOf l + 3) * (kStarOf l * M - 2 * o - kOne l * M + 1) := by
  obtain ⟨h1, h2⟩ := q_facts (l := l) ho
  have hd : 3 * M ≤ kStarOf l * M - 2 * o - kOne l * M := by omega
  calc kStarOf l * M - 2 * o + 3 * M ≤ kStarOf l * M + 3 * M := by omega
    _ ≤ (kStarOf l + 3) * (3 * M) := by nlinarith
    _ ≤ (kStarOf l + 3) * (kStarOf l * M - 2 * o - kOne l * M + 1) := Nat.mul_le_mul_left _ (by omega)

/-- **Steps 1-3 with the parameters.** -/
theorem count_event (hPoly : QD.M5Polynomial.Stmt) (hMatch : QD.M5MatchingClaim.Stmt) (hCB : QD.CauchyBinet.Stmt)
    (hMin : QD.M5Minors.Stmt) (hE : QD.ExteriorPowerFormula.Stmt) (hP : QD.Products.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) (hPaths : QD.Paths.Stmt) (hRays : QD.OutwardRaysClaim.Stmt)
    {Λ' : Finset Site} {M : ℕ} (x₀ : Site) (l N Rc : ℕ)
    (hbig : ∀ y : Site, (∀ i, |y i - x₀ i| ≤ sideOf Rc (rZero l)) → y ∈ Λ')
    {cg : ℝ} (hcg : 0 < cg) (hC : cg ≤ 1) (hMp : polyStart hPoly hcg hC 27 ≤ M)
    (hMm : momStart hMin 4 hcg hC 27 ≤ M) (hM : 16 ≤ M) (sd : Λ' × Fin M → Λ' × Fin M → ℝ)
    (hlaw : M5.IsBlockGaussianLaw (cutSites (nnGraph Λ') (ballSites Λ' x₀ l)) cg 1 M (gaussMatLaw sd))
    {z : ℂ} (hz : 0 < z.im) (hzn : ‖z‖ ≤ 4) {νe x D : ℝ} (hνe : 0 < νe) (hx : 0 < x)
    (h₁ : momConst hMin 4 hcg hC 27 * ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) ≤ nuStarOf l νe * x / 32)
    (h₂ : polyConst hPoly hcg hC 27 * ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) ≤ nuStarOf l νe * x / 32)
    (hq : ((kOne l * M : ℕ) : ℝ) ^ shellBound l ≤ Real.exp (nuStarOf l νe * x / 32))
    (hA : (((N + 1) * ((2 * Rc + 1) ^ 3 + 1) ^ N : ℕ) : ℝ) * (2 : ℝ) ^ shellBound l * 3 ≤ Real.exp x)
    (hD : (D + 1) * x ≤ nuStarOf l νe * M * x / 16) :
    ∃ BadC : Set (Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ),
      gaussMatLaw sd BadC ≤ ENNReal.ofReal (Real.exp (-(D * x))) ∧
      ∀ H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ, H.IsHermitian →
        decouple (orbitalsOf M (ballSites Λ' x₀ l)) H ∉ BadC → ∀ A ∈ candidates Λ' x₀ N Rc,
        kStarOf l * M ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) (orbitalsOf M A))
          (Real.exp (-(nuStarOf l νe * x))) →
        ∀ 𝒜 ⊆ shellSet x₀ (l + 1), 𝒜.Nonempty →
          𝒜.card * M - M / 8 ≤ eigCountAtLeast (matImPart (matCompress (geOf (orbitalsOf M (ballSites Λ' x₀ l))
            (deletedResolvent H z (orbitalsOf M (ballSites Λ' x₀ l)))) 𝒜 𝒜)) (Real.exp (-(νe * x))) := by
  classical
  set ν := nuStarOf l νe with hν
  have hν0 : 0 < ν := nuStarOf_pos l hνe
  have hb := card_shellBall_le x₀ l
  have hs := card_shellSet_le x₀ l
  have hbB : (shellBall x₀ l).card ≤ ballBound l := hb
  have hsB : (shellSet x₀ (l + 1)).card ≤ shellBound l := hs
  have ho : (orbitalsOf M (ballSites Λ' x₀ l)).card ≤ ballBound l * M := by
    rw [card_orbitalsOf']
    exact Nat.mul_le_mul_right M (card_ballSites_le x₀ l)
  obtain ⟨hq₁, hq₁'⟩ := q_facts (l := l) ho
  have hK1 : 1 ≤ kOne l := by unfold kOne; omega
  have hq₂ : 1 ≤ kOne l * M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hq₂big : M * ((shellBall x₀ l).card + (shellSet x₀ (l + 1)).card) ^ 3 + (shellSet x₀ (l + 1)).card * M <
      kOne l * M := by
    have h3 : ((shellBall x₀ l).card + (shellSet x₀ (l + 1)).card) ^ 3 ≤ (ballBound l + shellBound l) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    have e : kOne l * M = (ballBound l + shellBound l) ^ 3 * M + shellBound l * M + M := by unfold kOne; ring
    have h4 := Nat.mul_le_mul_right M h3
    have h5 := Nat.mul_le_mul_right M hsB
    rw [e, mul_comm M]
    omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hy : 0 ≤ ν * M * x := by positivity
  set W : ℝ := ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) with hW
  have hC₁ := momConst_pos hMin 4 hcg hC 27
  have hC₂ := polyConst_pos hPoly hcg hC 27
  obtain ⟨BadC, hBad, hgood⟩ := count_all hPoly hMatch hCB hMin hE hP hI hPaths hRays x₀ l Rc (rZero l) hbig
    (by unfold rZero; omega) (by unfold rZero; omega) hcg hC hMp hMm sd hlaw hz hzn (kStar := kStarOf l)
    (q₂ := kOne l * M) (m := M / 8) hq₂ hq₂big (le_trans (Nat.le_add_right _ _) hq₁) (by omega) (T₀ := Real.exp (ν * M * x))
    (ε₀ := Real.exp (-(ν * M * x))) (lam := Real.exp (-(ν * (kStarOf l + 3) * x))) (τ₁ := Real.exp (-(ν * x)))
    (τ := Real.exp (-(νe * x))) (β := 3 * Real.exp (-(ν * M * x / 16))) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith)) (lam_pow_le hν0.le hx.le (lam_cond ho))
    (fun k hk1 hk2 => by
      refine num_lt hx ?_
      have hk : (k : ℝ) ≤ shellBound l := by exact_mod_cast hk2.trans hsB
      have hm : (M : ℝ) ≤ 16 * ((M / 8 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ 16 * (M / 8) by omega)
      have e := nuStarOf_mul l νe
      rw [← hν] at e
      have h1 : ν * M * (5 + ((kStarOf l : ℝ) + 3) * k) ≤ ν * M * (5 + ((kStarOf l : ℝ) + 3) * shellBound l) := by
        gcongr
      have h2 : ν * M * (5 + ((kStarOf l : ℝ) + 3) * shellBound l) = νe * M / 32 := by
        rw [mul_right_comm, e]
        ring
      nlinarith)
    (candidates Λ' x₀ N Rc) (fun A hA => near_of_mem_candidates hA)
    (fun A hA k _ hk2 => by
      have hW' : ((candOf Λ' x₀ l Rc (rZero l) A).card : ℝ) ≤ W := by
        rw [hW]
        exact_mod_cast card_candOf_le (card_le_of_mem_candidates hA) (near_of_mem_candidates hA)
      have hq1 : (1 : ℝ) ≤ ((kOne l * M : ℕ) : ℝ) := by exact_mod_cast hq₂
      refine beta_le (s := shellBound l) hy hC₁.le hC₂.le hMr.le hW' ?_ ?_ hq1 (hk2.trans hsB) ?_
      · have := mul_le_mul_of_nonneg_left h₁ hMr.le
        nlinarith
      · have := mul_le_mul_of_nonneg_left h₂ hMr.le
        nlinarith
      · rw [pow_mul]
        calc (((kOne l * M : ℕ) : ℝ) ^ shellBound l) ^ M ≤ Real.exp (ν * x / 32) ^ M :=
              pow_le_pow_left₀ (by positivity) hq M
          _ = Real.exp (ν * M * x / 32) := by
              rw [← Real.exp_nat_mul]
              ring_nf)
  refine ⟨BadC, hBad.trans ?_, fun H hH hHB A hA hcnt 𝒜 h𝒜 hne => hgood H hH hHB A hA hcnt 𝒜 h𝒜 hne⟩
  rw [Finset.card_powerset, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((candidates Λ' x₀ N Rc).card : ℝ) ≤ (((N + 1) * ((2 * Rc + 1) ^ 3 + 1) ^ N : ℕ) : ℝ) := by
    exact_mod_cast card_candidates_le Λ' x₀ N Rc
  have hpow : (((2 ^ (shellSet x₀ (l + 1)).card : ℕ)) : ℝ) ≤ (2 : ℝ) ^ shellBound l := by
    rw [Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ (by norm_num) hsB
  refine total_le (s := ((2 ^ (shellSet x₀ (l + 1)).card : ℕ) : ℝ)) ?_ ?_
  · calc ((candidates Λ' x₀ N Rc).card : ℝ) * ((2 ^ (shellSet x₀ (l + 1)).card : ℕ) : ℝ) * 3
        ≤ (((N + 1) * ((2 * Rc + 1) ^ 3 + 1) ^ N : ℕ) : ℝ) * (2 : ℝ) ^ shellBound l * 3 := by gcongr
      _ ≤ Real.exp x := hA
  · exact hD

end QD.M14Exterior
