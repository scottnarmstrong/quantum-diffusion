module

public import QD.Statements.M6.Short
public import QD.Proofs.M9Cells.Convert
public import QD.Lib.M9CellsShared

/-!
# The auxiliary estimates for short cell sides, from Proposition 10.1

§14.3: for `ℓ < M^{b b₃}`, "use Proposition 10.1 and Proposition 10.3 directly through `h ≤ M^{b b₃+1}`".
At time one with `η = k^{-2}` the length is `h = k`; Proposition 10.1 at order `30000` gives the profile and the conjugate distance
on
the singleton grid.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate NNReal ENNReal

namespace QD.M9Cells

/-- Proposition 10.1 at time one: the auxiliary estimates for `k ≤ M^e`. -/
lemma short_range (hSh : QD.Short.Stmt) {β cstar : ℝ} (hβ : -2 < -β) (hββ : -β ≤ β) (hβ2 : β < 2) (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) : ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∀ e : ℝ, 0 < e → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ (M₀ K₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ k n : ℕ, K₀ ≤ k → (k : ℝ) ≤ (M : ℝ) ^ e → k ≤ n →
    Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λa : Finset (Fin 3 → ℤ), IsCubeOfSide Λa n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, E ∈ Set.Icc (-β) β → ∀ r : ℕ, (k : ℝ) ^ (1.02 : ℝ) ≤ r →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    P {ω | ¬ AuxGood (walkMatrix c Λa) (hermitianBM (walkMatrix c Λa) W 1 ω) E k c₀ r} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-(1 : ℝ))) := by
  obtain ⟨Cp, hCp, h1⟩ := hSh (-β) β hβ hββ hβ2 cstar hc0 hc1 1 one_pos
  refine ⟨Cp, hCp, fun Cpr hCpr e he c₀ hc₀ => ?_⟩
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨c₁, C₁, L₀, -, -, -, h2⟩ := h1 Cpr hCpr
  obtain ⟨Cq, hCq, h3⟩ := h2 e he 30000 (by norm_num)
  obtain ⟨M1, h4⟩ := h3 1 one_pos
  obtain ⟨K₁, hK₁⟩ := far_profile hCpr0
  obtain ⟨M2, h5⟩ := eventually_atTop.1 (QD.Lib.M9CellsShared.eventually_mul_rpow_le 1 (p := 0.49) (by norm_num) hc₀)
  refine ⟨max M1 M2, max K₁ (⌈Cq⌉₊ + 1), fun M hM k n hk hke hkn hlog Λa hΛa c hcl hcd E hE r hr Ω mΩ P ℱ W hW => ?_⟩
  rw [max_le_iff] at hM hk
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left _ _) hk.2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkR1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hη : 0 < (k : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hη1 : (n : ℝ) ^ (-2 : ℝ) ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hk0 hkn' (by norm_num)
  have hη2 : (k : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hkR1 (by norm_num)
  have hCqk : Cq ≤ k := by
    have h := Nat.le_ceil Cq
    have h' : ((⌈Cq⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.2
    push_cast at h'
    linarith
  have hmain := (h4 M hM.1 n hlog Λa hΛa c hcl hcd E hE.1 hE.2 ((k : ℝ) ^ (-2 : ℝ)) (Or.inr ⟨hη1, hη2⟩)
    Ω mΩ P ℱ W hW).1
  refine (measure_mono fun ω hω => ?_).trans hmain
  intro hall
  apply hω
  have hr1 : heightLength (1 - ((1 : ℝ≥0) : ℝ)) ((k : ℝ) ^ (-2 : ℝ)) ≤ min ((M : ℝ) ^ e) (1 * n) := by
    rw [NNReal.coe_one, heightLength_one (by omega), one_mul]
    exact le_min hke hkn'
  obtain ⟨⟨g, hg⟩, hall'⟩ := hall 1 ⟨le_of_eq NNReal.coe_one, fun h => absurd h hη.ne', hr1⟩
  simp only [hη, ite_true] at hg hall'
  obtain ⟨hb, -, hd⟩ := hall' g hg
  rw [NNReal.coe_one] at hb hd
  refine auxGood_of_bounds (g := g) (𝒬 := cellAverage (M6.singletonGrid Λa)) (by omega) hc₀.le ?_ fun x y hxy => ?_
  · refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    have := h5 M hM.2
    rw [one_mul] at this
    exact this
  · refine (hb x y).trans ?_
    rw [heightLength_one (by omega)]
    exact hK₁ k hk.1 30000 le_rfl Cq hCqk x.1 y.1 (hr.trans (by exact_mod_cast hxy))

end QD.M9Cells
