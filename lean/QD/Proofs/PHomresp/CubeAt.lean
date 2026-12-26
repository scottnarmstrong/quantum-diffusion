module

public import QD.Statements.M11.WeakClaim
public import QD.Statements.M11.EllipticClaim
public import QD.Statements.M11.M11Form
public import QD.Proofs.PHomresp.WeakForm
public import QD.Lib.SlidingAverage
public import QD.Lib.M11CorrectorFields.Setup

/-!
# Proposition 16.3: the facts on the cube from (16.16), (16.18) and Lemma 16.5 (proof of Proposition 16.3)

`cube_at`: under the common prefix of `QD.WeakClaim.Stmt`, `QD.EllipticClaim.Stmt` and `QD.M11Form.Stmt`, the facts used by the
proof: the kernel of `B_J` on (C3) samples (`KernelFacts`) and, on the event of Lemma 16.5, the inverse, the minimizing split and
the weak equation in the form `aform`, the coercivity of `B^Λ`, and the bounds on `T`, `ϖ` and `υ` (`CubeFacts`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PHomresp

variable {M : ℕ}

/-- The kernel of `B_J` on one sample: symmetry, range, covariance. -/
def KernelFacts (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) : Prop :=
  (∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) ∧
  (∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0) ∧
  (∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b) ∧
  ∀ z x, auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z)

/-- The facts on the cube used by the proof. -/
def CubeFacts (cstar CF : ℝ) (M : ℕ) (cf : Cond) (a₀ : Site) (n : ℕ) (J E : ℝ)
    (H' : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g : cube a₀ n → ℂ) : Prop :=
  let Λ := cube a₀ n
  let S := walkMatrix cf Λ
  let τ := tauOf J
  let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
  let 𝒬 := slidingAverage Λ (ellOf J)
  let υ := massRatio g (vStarReal E)
  let T := slidingTransform 𝒬 υ
  let ϖ := transposeSum T
  let Cs := symPart (slidingComparison S 𝒬 τ (vStarReal E) g G)
  IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
  (∃ L : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ) × (Λ → ℂ), (∀ u, (L u).1 + (J : ℂ) • (L u).2 = u) ∧
    ∀ r : ℝ, 0 < r → ∀ (ζ : ℂ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (u : Λ → ℂ),
      (∀ vw' : (Λ → ℂ) × (Λ → ℂ), aform (cubeB cf a₀ n J E H' g) r J ζ ϖ vw' (L u) =
        scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (cubeSource T r f)) ↔ IsCubeResponse r τ Cs T ζ f u) ∧
  (∀ p, cstar / 2 * cubeNorm Λ p ^ 2 ≤ cubeB cf a₀ n J E H' g p p ∧ cubeB cf a₀ n J E H' g p p ≤ 2 * cubeNorm Λ p ^ 2) ∧
  matOpNorm (T - 1) ≤ |CF| * (M : ℝ) ^ (-(0.40 : ℝ)) ∧ (∀ x, ‖ϖ x - 1‖ ≤ |CF| * (M : ℝ) ^ (-(0.40 : ℝ))) ∧
  ∀ x : Λ, ∑ y, QD.Lib.SlidingAverage.avgReal Λ (ellOf J) y x * |υ y - 1| ^ 2 ≤ |CF| * (M : ℝ) ^ (-(0.90 : ℝ))

lemma le_abs_mul_rpow {C x : ℝ} (M : ℕ) (h : x ≤ C * (M : ℝ) ^ (-(0.40 : ℝ))) : x ≤ |C| * (M : ℝ) ^ (-(0.40 : ℝ)) :=
  h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

lemma form_real {a b c : ℝ} {d : ENNReal} (h : ENNReal.ofReal a + d ≤ ENNReal.ofReal b) (hc : 0 ≤ c) (hb : b ≤ c) :
    a ≤ c := by
  have h1 : ENNReal.ofReal a ≤ ENNReal.ofReal b := le_self_add.trans h
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h1 with h2 | h2
  · exact h2.trans hb
  · exact h2.trans hc

/-- **The facts on the cube.** -/
theorem cube_at (hW : QD.WeakClaim.Stmt) (hE : QD.EllipticClaim.Stmt) (hF : QD.M11Form.Stmt) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
    ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
    ∃ (CF : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc lo hi, ∀ j : ℕ,
      (∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf (lengthJ M p.B j)) (auxParam E (lengthJ M p.B j)) sol →
        ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) → KernelFacts sol E (lengthJ M p.B j) ω) ∧
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (a₀ : Site) (n : ℕ) (𝒢 : Finpartition (cube a₀ n)),
        IsDatumAtLevel (Set.Icc lo hi) M p.B Cbulk j (cube a₀ n) n E 𝒢 [] →
      ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
      ∀ H' : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ,
        GoodAtLevel Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG cf j E 𝒢 [] a e H' →
      ∀ g : cube a₀ n → ℂ, IsPositiveBranch H' (walkMatrix cf (cube a₀ n)) (timeOf (lengthJ M p.B j)) E g →
        CubeFacts cstar CF M cf a₀ n (lengthJ M p.B j) E H' g := by
  intro cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨Cp₁, Cb₁, hW⟩ := hW cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨Cp₂, Cb₂, hE⟩ := hE cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨Cp₃, Cb₃, hF⟩ := hF cstar hc0 hc1 lo hi hlo hle hhi
  refine ⟨max Cp₁ (max Cp₂ Cp₃), max Cb₁ (max Cb₂ Cb₃), fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, E₁, q₁, m₁, hW⟩ := hW Cpr Cbulk (le_of_max_le_left hCpr) (le_of_max_le_left hCbulk)
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, E₂, q₂, m₂, hE⟩ := hE Cpr Cbulk ((le_max_left _ _).trans ((le_max_right _ _).trans hCpr))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hCbulk))
  obtain ⟨ν₃, γ₃, hν₃, hγ₃, E₃, q₃, m₃, hF⟩ := hF Cpr Cbulk ((le_max_right _ _).trans ((le_max_right _ _).trans hCpr))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCbulk))
  refine ⟨min ν₁ (min ν₂ ν₃), min γ₁ (min γ₂ γ₃), lt_min hν₁ (lt_min hν₂ hν₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun x y z => max (E₁ x y z) (max (E₂ x y z) (E₃ x y z)), fun t => max (q₁ t) (max (q₂ t) (q₃ t)),
    fun t => max (m₁ t) (max (m₂ t) (m₃ t)), ?_⟩
  intro p hp k1 k2 k3 k4 hν hγ Cemp hCemp hq hqm hm
  obtain ⟨G₁, hW⟩ := hW p hp k1 k2 k3 k4 (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    (le_of_max_le_left hCemp) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm)
  obtain ⟨G₂, hE⟩ := hE p hp k1 k2 k3 k4 (hν.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Cemp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hCemp)) ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) hqm
    ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨G₃, hF⟩ := hF p hp k1 k2 k3 k4 (hν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Cemp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCemp)) ((le_max_right _ _).trans ((le_max_right _ _).trans hq))
    hqm ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  refine ⟨max G₁ (max G₂ G₃), fun CG hCG => ?_⟩
  obtain ⟨MW, hW⟩ := hW CG (le_of_max_le_left hCG)
  obtain ⟨CE, ME, hE⟩ := hE CG ((le_max_left _ _).trans ((le_max_right _ _).trans hCG))
  obtain ⟨CF, MF, hF⟩ := hF CG ((le_max_right _ _).trans ((le_max_right _ _).trans hCG))
  refine ⟨CF, max MW (max ME MF), fun M hM E hEm j => ?_⟩
  have hE' := hE M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) E
    (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hEm) j
  refine ⟨fun sol hsol ω hω1 hω2 => ?_, fun cf hcf1 hcf2 a₀ n 𝒢 hd a e ha0 ha he0 he H' hG g hg => ?_⟩
  · obtain ⟨-, -, hs, hr, -, hcov⟩ := hE'.1 sol hsol ω hω1 hω2
    exact ⟨hs, hr, fun z x a y b => (hcov z x).1 a y b, fun z x => (hcov z x).2⟩
  have hWg := hW M (le_of_max_le_left hM) cf hcf1 hcf2 j E a₀ n 𝒢 hd a e ha0 ha he0 he H' hG g hg
  have hEg := hE'.2 cf hcf1 hcf2 a₀ n 𝒢 hd a e ha0 ha he0 he H' hG g hg
  have hFg := hF M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) cf hcf1 hcf2 j n (cube a₀ n) E 𝒢 hd a e ha0 ha
    he0 he H' hG g hg
  obtain ⟨hU, -, ⟨L, hL⟩, hweq⟩ := hWg
  obtain ⟨-, -, hF1, -, -, hF2, -⟩ := hFg
  refine ⟨hU, ⟨L, fun u => (hL u).1.1, fun r hr ζ f u => ?_⟩, hEg, ?_, ?_, ?_⟩
  · have h := hweq r hr ζ f u (L u) (hL u).1
    have hs := (hL u).1.1
    refine Iff.trans ?_ h
    refine forall_congr' fun vw' => ?_
    unfold aform
    rw [hs]
    rfl
  · have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h := form_real hF1 (mul_nonneg (abs_nonneg _) hM0) (le_abs_mul_rpow M le_rfl)
    have hs : 0 ≤ ⨆ x : cube a₀ n, ‖transposeSum (slidingTransform (slidingAverage (cube a₀ n) (ellOf (lengthJ M p.B j)))
        (massRatio g (vStarReal E))) x - 1‖ := Real.iSup_nonneg fun x => norm_nonneg _
    linarith
  · intro x
    have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h := form_real hF1 (mul_nonneg (abs_nonneg _) hM0) (le_abs_mul_rpow M le_rfl)
    have hx := le_ciSup (Set.finite_range fun x : cube a₀ n => ‖transposeSum (slidingTransform (slidingAverage (cube a₀ n)
        (ellOf (lengthJ M p.B j))) (massRatio g (vStarReal E))) x - 1‖).bddAbove x
    have h0 : 0 ≤ matOpNorm (slidingTransform (slidingAverage (cube a₀ n) (ellOf (lengthJ M p.B j)))
      (massRatio g (vStarReal E)) - 1) := norm_nonneg _
    linarith
  · intro x
    have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-(0.90 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx := le_ciSup (Set.finite_range fun x : cube a₀ n => ∑ y, (slidingAverage (cube a₀ n) (ellOf (lengthJ M p.B j))
        y x).re * |massRatio g (vStarReal E) y - 1| ^ 2).bddAbove x
    have h2 := sq_nonneg (matOpNorm (slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E)) - 1))
    have e : ∀ y, (slidingAverage (cube a₀ n) (ellOf (lengthJ M p.B j)) y x).re =
        QD.Lib.SlidingAverage.avgReal (cube a₀ n) (ellOf (lengthJ M p.B j)) y x := fun y => by
      rw [QD.Lib.SlidingAverage.slidingAverage_apply, Complex.ofReal_re]
    simp only [e] at hx
    have hC : (CF : ℝ) * (M : ℝ) ^ (-(0.90 : ℝ)) ≤ |CF| * (M : ℝ) ^ (-(0.90 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self CF) hM0
    linarith

end QD.PHomresp
