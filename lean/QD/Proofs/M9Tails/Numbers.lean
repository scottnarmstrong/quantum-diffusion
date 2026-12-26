module

public import QD.Proofs.M9Tails.JPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 14.18: the choice of the numbers of terms and of the profile order (proof of Lemma 14.18)

"In choosing the orders we first fix the number of trial terms, then the accuracy and number of support terms, and only then the
further profile order. All retained products have fixed length and factors bounded by fixed powers of `n`."

With `Jm = J^{1/B}`, `|𝒜| ≤ Jm^{B_s}` and `σ = (3B_s + 100)/B ≤ 10⁻³`: the number `n` of trial terms is chosen from the target
exponent `E` (`n^{-N} ≥ J^{-E}`), the number `K` of support terms from `n`, and the profile order `q₁` from `K`. The sizes are
bounded by powers of `J` (`QD.M9Tails.jp_mul` …) and the exponents compared linearly.
-/

@[expose] public section

open Filter

namespace QD.M9Tails

/-- Eventually `C ≤ J^δ`. -/
lemma eventually_le_rpow (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ J : ℝ in atTop, C ≤ J ^ δ :=
  (tendsto_rpow_atTop hδ).eventually_ge_atTop C

/-- `(1 + r/(Cq J))^{-q/2} ≤ J^{-γq/80}` when `r = J^{1+γ/20}` and `Cq ≤ J^{γ/40}`. -/
lemma far_profile_le {J Cq γ q : ℝ} (hJ : 1 ≤ J) (hCq : 0 < Cq) (hq : 0 ≤ q) (h : Cq ≤ J ^ (γ / 40)) :
    (1 + J ^ (1 + γ / 20) / (Cq * J)) ^ (-(q / 2)) ≤ J ^ (-(γ * q / 80)) := by
  have hJ0 : 0 < J := by linarith
  have e : J ^ (1 + γ / 20) / (Cq * J) = J ^ (γ / 20) / Cq := by
    rw [Real.rpow_add hJ0, Real.rpow_one]
    field_simp
  have h1 : J ^ (γ / 40) ≤ J ^ (γ / 20) / Cq := by
    rw [le_div_iff₀ hCq]
    have e2 : J ^ (γ / 20) = J ^ (γ / 40) * J ^ (γ / 40) := by
      rw [← Real.rpow_add hJ0]; ring_nf
    rw [e2]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hJ0.le _)
  have h2 : J ^ (γ / 40) ≤ 1 + J ^ (1 + γ / 20) / (Cq * J) := by
    rw [e]; linarith
  calc (1 + J ^ (1 + γ / 20) / (Cq * J)) ^ (-(q / 2)) ≤ (J ^ (γ / 40)) ^ (-(q / 2)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h2 (by linarith)
    _ = J ^ (-(γ * q / 80)) := by
        rw [← Real.rpow_mul hJ0.le]; ring_nf

/-- A sum of two powers, at the cost `J^δ ≥ 2`. -/
lemma jp_add' {J x y a b c δ : ℝ} (hJ : 0 < J) (h2 : 2 ≤ J ^ δ) (hx : x ≤ J ^ a) (hy : y ≤ J ^ b) (hJ1 : 1 ≤ J)
    (ha : a ≤ c - δ) (hb : b ≤ c - δ) : x + y ≤ J ^ c := by
  have h1 := jp_mono hJ1 hx ha
  have h3 := jp_mono hJ1 hy hb
  have e : J ^ c = J ^ δ * J ^ (c - δ) := by rw [← Real.rpow_add hJ]; ring_nf
  have hp : 0 ≤ J ^ (c - δ) := Real.rpow_nonneg hJ.le _
  rw [e]
  nlinarith

/-- `J^{-2δ} ≤ 1/4` when `J^δ ≥ 4`. -/
lemma rpow_neg_two_le {J δ : ℝ} (hJ0 : 0 < J) (h4 : 4 ≤ J ^ δ) : J ^ (-(2 * δ)) ≤ 1 / 4 := by
  have e : J ^ (-(2 * δ)) * (J ^ δ * J ^ δ) = 1 := by
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, show -(2 * δ) + (δ + δ) = 0 by ring, Real.rpow_zero]
  have hXX : 16 ≤ J ^ δ * J ^ δ := by
    have := mul_le_mul h4 h4 (by norm_num) (by linarith)
    linarith
  rw [eq_inv_of_mul_eq_one_left e]
  calc (J ^ δ * J ^ δ)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hXX
    _ ≤ 1 / 4 := by norm_num

/-- The sizes of the support series: `ψ`, `ψυ` and the ratio `2ψυ`. -/
lemma sizes_psi {J δ σ γ1 Jm a KG c : ℝ} (hJ0 : 0 < J) (hJ1 : 1 ≤ J) (h4 : 4 ≤ J ^ δ) (hδ : δ = 1 / 1000)
    (hσ : σ ≤ δ) (hσ0 : 0 ≤ σ) (hγ1 : 0 < γ1) (hγ1' : γ1 ≤ δ) (hJm : Jm ≤ J ^ σ) (hJm0 : 0 ≤ Jm) (ha : a ≤ J ^ σ)
    (ha0 : 0 ≤ a) (hKG : KG = J ^ γ1) (hc : c ≤ J ^ (σ + -(1 / 4 : ℝ))) :
    let ψ := 2 * Jm + (2 * Jm) ^ 2 * (a ^ 2 * (2 * KG))
    ψ ≤ J ^ (4 * σ + 4 * δ + γ1) ∧ 0 ≤ ψ ∧ 2 * ψ * (a ^ 2 * c) ≤ J ^ (-(1 / 10 : ℝ)) ∧
      ψ * (a ^ 2 * c) ≤ 1 / 4 ∧ a * (2 * ψ) ≤ J ^ (300 : ℝ) ∧ a * ψ ≤ J ^ (1 : ℝ) := by
  intro ψ
  have h2 : (2 : ℝ) ≤ J ^ δ := by linarith
  have hKG0 : 0 ≤ KG := by rw [hKG]; exact Real.rpow_nonneg hJ0.le _
  have hv : 2 * Jm ≤ J ^ (δ + σ) := jp_mul hJ0 h2 hJm (by norm_num)
  have hKG2 : 2 * KG ≤ J ^ (δ + γ1) := jp_mul hJ0 h2 hKG.le (by norm_num)
  have ha2 : a ^ 2 ≤ J ^ ((2 : ℕ) * σ) := jp_pow hJ0 ha ha0 2
  have hv2 : (2 * Jm) ^ 2 ≤ J ^ ((2 : ℕ) * (δ + σ)) := jp_pow hJ0 hv (by positivity) 2
  have hψ : ψ ≤ J ^ (4 * σ + 4 * δ + γ1) := by
    have h1 := jp_mul hJ0 hv2 (jp_mul hJ0 ha2 hKG2 (by positivity)) (by positivity)
    exact jp_add' hJ0 h2 hv h1 hJ1 (by linarith) (by push_cast; linarith)
  have hψ0 : 0 ≤ ψ := by positivity
  have hυ : a ^ 2 * c ≤ J ^ ((2 : ℕ) * σ + (σ + -(1 / 4 : ℝ))) := jp_mul hJ0 ha2 hc (by positivity)
  have hψυ := jp_mul hJ0 hψ hυ hψ0
  refine ⟨hψ, hψ0, ?_, ?_, ?_, ?_⟩
  · have h1 := jp_mul hJ0 h2 hψυ (by norm_num)
    rw [mul_assoc]
    exact jp_mono hJ1 h1 (by push_cast; linarith)
  · exact (jp_mono hJ1 hψυ (show _ ≤ -(2 * δ) by push_cast; linarith)).trans (rpow_neg_two_le hJ0 h4)
  · exact jp_mono hJ1 (jp_mul hJ0 ha (jp_mul hJ0 h2 hψ (by norm_num)) ha0) (by linarith)
  · exact jp_mono hJ1 (jp_mul hJ0 ha hψ ha0) (by linarith)

/-- The ratio of the trial series. -/
lemma sizes_rho {J δ γ1 qm Cpr C1 : ℝ} (hJ0 : 0 < J) (hJ1 : 1 ≤ J) (hC4 : 4 * C1 ≤ J ^ δ) (hδ : δ = 1 / 1000)
    (hγ1' : γ1 ≤ δ) (hC1 : C1 = 2 * (2 : ℝ) ^ ((qm + 1) / 2) * √54 * Cpr * qm) (hqm : 0 ≤ qm) (hC : 0 ≤ Cpr) :
    let ρ₀ := 2 * (2 : ℝ) ^ ((qm + 1) / 2) * (√54 * (Cpr * qm * J) * J ^ (-2 : ℝ) * J ^ (1 / 2 + γ1)) * J ^ γ1
    0 ≤ ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 2 * ρ₀ ≤ J ^ (-(1 / 4 : ℝ)) := by
  intro ρ₀
  have hρ₀e : ρ₀ = C1 * J ^ (-(1 / 2 : ℝ) + 2 * γ1) := by
    have e : J * J ^ (-2 : ℝ) * J ^ (1 / 2 + γ1) * J ^ γ1 = J ^ (-(1 / 2 : ℝ) + 2 * γ1) := by
      rw [show J * J ^ (-2 : ℝ) = J ^ (1 + -2 : ℝ) by rw [Real.rpow_add hJ0, Real.rpow_one],
        ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
      ring_nf
    rw [← e, hC1]
    ring
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have h4ρ₀ : 4 * ρ₀ ≤ J ^ (δ + (-(1 / 2 : ℝ) + 2 * γ1)) := by
    rw [hρ₀e, ← mul_assoc]
    exact jp_mul hJ0 hC4 le_rfl (by positivity)
  have hρ₀0 : 0 ≤ ρ₀ := by rw [hρ₀e]; positivity
  refine ⟨hρ₀0, ?_, ?_⟩
  · have := jp_mono hJ1 h4ρ₀ (show δ + (-(1 / 2 : ℝ) + 2 * γ1) ≤ 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  · exact jp_mono hJ1 ((show 2 * ρ₀ ≤ 4 * ρ₀ by linarith).trans h4ρ₀) (by linarith)

/-- The tail of `(At + V)⁻¹` after the support series. -/
lemma sizes_tG {J δ σ γ1 eqn L Λc ε b aψ ψ θ W : ℝ} {K : ℕ} (hJ0 : 0 < J) (hJ1 : 1 ≤ J) (h2 : 2 ≤ J ^ δ)
    (hδ : δ = 1 / 1000) (hσ : σ ≤ δ) (hγ1' : γ1 ≤ δ) (hΛ0 : 0 ≤ Λc) (hΛ : Λc ≤ J ^ (241 : ℝ))
    (hε : ε ≤ J ^ (σ + -eqn)) (hε0 : 0 ≤ ε) (hb : b ≤ J ^ σ) (hb0 : 0 ≤ b) (haψ : aψ ≤ J ^ (1 : ℝ)) (haψ0 : 0 ≤ aψ)
    (hψ : ψ ≤ J ^ (4 * σ + 4 * δ + γ1)) (hψ0 : 0 ≤ ψ) (hθ : θ ≤ J ^ (-(1 / 10 : ℝ))) (hθ0 : 0 ≤ θ)
    (hW : W = J ^ (300 : ℝ)) (hKδ : (K : ℝ) ≤ J ^ δ) (heqn : eqn = L + 300 * (2 * K + 2) + 2000)
    (hK' : 10 * L + 10000 ≤ (K : ℝ)) (hL0 : 0 ≤ L) :
    Λc * ε + ((Λc * ε * aψ + Λc * b * (K * (K * W ^ (2 * K + 2) * (Λc * ε)) + Λc * (θ ^ K * ψ))) * (Λc * b) +
        Λc * b * aψ * (Λc * ε)) ≤ J ^ (-L - 50) := by
  have hT1 : Λc * ε ≤ J ^ (241 + (σ + -eqn)) := jp_mul hJ0 hΛ hε hΛ0
  have hT10 : 0 ≤ Λc * ε := by positivity
  have hT5 : Λc * b ≤ J ^ (241 + σ) := jp_mul hJ0 hΛ hb hΛ0
  have hT50 : 0 ≤ Λc * b := by positivity
  have hWp : W ^ (2 * K + 2) ≤ J ^ (((2 * K + 2 : ℕ) : ℝ) * 300) :=
    jp_pow hJ0 hW.le (by rw [hW]; exact Real.rpow_nonneg hJ0.le _) _
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.rpow_nonneg hJ0.le _
  have hT3 : (K : ℝ) * (K * W ^ (2 * K + 2) * (Λc * ε)) ≤
      J ^ (δ + (δ + ((2 * K + 2 : ℕ) : ℝ) * 300 + (241 + (σ + -eqn)))) :=
    jp_mul hJ0 hKδ (jp_mul hJ0 (jp_mul hJ0 hKδ hWp (Nat.cast_nonneg _)) hT1 (by positivity)) (Nat.cast_nonneg _)
  have hθK : θ ^ K ≤ J ^ ((K : ℝ) * -(1 / 10 : ℝ)) := jp_pow hJ0 hθ hθ0 K
  have hT4 : Λc * (θ ^ K * ψ) ≤ J ^ (241 + ((K : ℝ) * -(1 / 10 : ℝ) + (4 * σ + 4 * δ + γ1))) :=
    jp_mul hJ0 hΛ (jp_mul hJ0 hθK hψ (by positivity)) hΛ0
  have hT34 : (K : ℝ) * (K * W ^ (2 * K + 2) * (Λc * ε)) + Λc * (θ ^ K * ψ) ≤ J ^ (-L - 600) := by
    refine jp_add' hJ0 h2 hT3 hT4 hJ1 ?_ ?_
    · rw [heqn]; push_cast; linarith
    · linarith
  have hT2 : Λc * ε * aψ ≤ J ^ (241 + (σ + -eqn) + 1) := jp_mul hJ0 hT1 haψ hT10
  have hin : Λc * ε * aψ + Λc * b * ((K : ℝ) * (K * W ^ (2 * K + 2) * (Λc * ε)) + Λc * (θ ^ K * ψ)) ≤
      J ^ (-L - 300) := by
    refine jp_add' hJ0 h2 hT2 (jp_mul hJ0 hT5 hT34 hT50) hJ1 ?_ ?_
    · rw [heqn]; linarith
    · linarith
  have hin0 : 0 ≤ Λc * ε * aψ + Λc * b * ((K : ℝ) * (K * W ^ (2 * K + 2) * (Λc * ε)) + Λc * (θ ^ K * ψ)) := by
    positivity
  have hT6 : Λc * b * aψ * (Λc * ε) ≤ J ^ (241 + σ + 1 + (241 + (σ + -eqn))) :=
    jp_mul hJ0 (jp_mul hJ0 hT5 haψ hT50) hT1 (by positivity)
  refine jp_add' hJ0 h2 hT1 (jp_add' hJ0 h2 (jp_mul hJ0 hin hT5 hin0) hT6 hJ1 (c := -L - 50 - δ) (by linarith) ?_) hJ1 ?_ (by linarith)
  · rw [heqn]; linarith
  · rw [heqn]; linarith

/-- The final comparison of the trial series. -/
lemma sizes_final {J δ γ1 E L tG τω RK ρ₀ KG Λc W : ℝ} {n : ℕ} (hJ0 : 0 < J) (hJ1 : 1 ≤ J) (h4 : 4 ≤ J ^ δ)
    (hδ : δ = 1 / 1000) (hγ1 : 0 ≤ γ1) (hγ1' : γ1 ≤ δ) (htG : tG ≤ J ^ (-L - 50)) (htG0 : 0 ≤ tG) (hL : L = E + 300 * n + 2000)
    (hn' : 4 * E + 1200 ≤ (n : ℝ)) (hE : 0 ≤ E) (hW : W = J ^ (300 : ℝ)) (hnδ : (n : ℝ) ≤ J ^ δ)
    (hτω : τω ≤ J ^ (0 : ℝ)) (hτω0 : 0 ≤ τω) (hR : RK ≤ J ^ (241 + (δ + γ1)))
    (h2ρ₀ : 2 * ρ₀ ≤ J ^ (-(1 / 4 : ℝ))) (hρ₀0 : 0 ≤ ρ₀) (hKG : KG = J ^ γ1) (hΛ0 : 0 ≤ Λc)
    (hΛ : Λc ≤ J ^ (241 : ℝ)) :
    n * (n * W ^ n * (tG * τω) * RK + W ^ n * tG) + Λc * ((2 * ρ₀) ^ n * (4 * KG)) ≤ J ^ (-E) := by
  have h2 : (2 : ℝ) ≤ J ^ δ := by linarith
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.rpow_nonneg hJ0.le _
  have hWn : W ^ n ≤ J ^ ((n : ℝ) * 300) := jp_pow hJ0 hW.le hW0 _
  have hP1 : (n : ℝ) * W ^ n * (tG * τω) * RK ≤ J ^ (δ + (n : ℝ) * 300 + ((-L - 50) + 0) + (241 + (δ + γ1))) :=
    jp_mul hJ0 (jp_mul hJ0 (jp_mul hJ0 hnδ hWn (Nat.cast_nonneg _)) (jp_mul hJ0 htG hτω htG0) (by positivity))
      hR (by positivity)
  have hP2 : W ^ n * tG ≤ J ^ ((n : ℝ) * 300 + (-L - 50)) := jp_mul hJ0 hWn htG (by positivity)
  have hP : (n : ℝ) * ((n : ℝ) * W ^ n * (tG * τω) * RK + W ^ n * tG) ≤ J ^ (-E - 1000) := by
    have h1 := jp_add' hJ0 h2 hP1 hP2 hJ1 (c := δ + (n : ℝ) * 300 + (-L - 50) + (241 + (δ + γ1)) + δ)
      (by linarith) (by linarith)
    exact jp_mono hJ1 (jp_mul hJ0 hnδ h1 (Nat.cast_nonneg _)) (by rw [hL]; linarith)
  have hρn : (2 * ρ₀) ^ n ≤ J ^ ((n : ℝ) * -(1 / 4 : ℝ)) := jp_pow hJ0 h2ρ₀ (by positivity) n
  have hQ : Λc * ((2 * ρ₀) ^ n * (4 * KG)) ≤ J ^ (-E - 50) := by
    have h1 := jp_mul hJ0 hΛ (jp_mul hJ0 hρn (jp_mul hJ0 h4 hKG.le (by norm_num)) (by positivity)) hΛ0
    exact jp_mono hJ1 h1 (by linarith)
  exact jp_add' hJ0 h2 hP hQ hJ1 (by linarith) (by linarith)

/-- The radius of the trial series. -/
lemma sizes_radius {J δ σ γ4 a r₁ : ℝ} {n K ρ : ℕ} (hJ0 : 0 < J) (hJ1 : 1 ≤ J) (h2 : 2 ≤ J ^ δ)
    (hδ : δ = 1 / 1000) (hσ : σ ≤ δ) (hγ4 : 0 < γ4) (ha : a ≤ J ^ σ) (ha0 : 0 ≤ a) (hr₁ : r₁ = J ^ (1 + γ4 / 20))
    (hρ2 : (ρ : ℝ) ≤ J ^ (1 / 2 : ℝ) + 1) (hnK : ((n : ℝ) + 1) * (2 * K + 3) ≤ J ^ (γ4 / 20)) :
    let rG := r₁ + (K * (a * ρ + r₁) + a * ρ) + r₁
    n * rG + rG ≤ J ^ (1 + γ4 / 10) := by
  intro rG
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; exact Real.rpow_nonneg hJ0.le _
  have haρ : a * ρ ≤ r₁ := by
    have h1 : (ρ : ℝ) ≤ J ^ (δ + 1 / 2) := by
      have h3 : (1 : ℝ) ≤ J ^ (1 / 2 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
      rw [Real.rpow_add hJ0]
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ J ^ (1 / 2 : ℝ))
      linarith
    rw [hr₁]
    exact jp_mono hJ1 (jp_mul hJ0 ha h1 ha0) (by linarith)
  have hrG : rG ≤ (2 * K + 3) * r₁ := by
    have : (K : ℝ) * (a * ρ + r₁) ≤ K * (2 * r₁) := by gcongr; linarith
    change r₁ + (K * (a * ρ + r₁) + a * ρ) + r₁ ≤ _
    linarith
  have hrG0 : 0 ≤ rG := by positivity
  calc (n : ℝ) * rG + rG = (n + 1) * rG := by ring
    _ ≤ (n + 1) * ((2 * K + 3) * r₁) := by gcongr
    _ = ((n + 1) * (2 * K + 3)) * r₁ := by ring
    _ ≤ J ^ (γ4 / 20) * J ^ (1 + γ4 / 20) := by rw [hr₁]; exact mul_le_mul_of_nonneg_right hnK (Real.rpow_nonneg hJ0.le _)
    _ = J ^ (1 + γ4 / 10) := by rw [← Real.rpow_add hJ0]; ring_nf


/-- `c = J_-^{25}(1+ρ)^{-1/2} ≤ J^{σ - 1/4}` for `ρ ≥ J^{1/2}`. -/
lemma sizes_c {J σ b : ℝ} {ρ : ℕ} (hJ0 : 0 < J) (hb : b ≤ J ^ σ) (hb0 : 0 ≤ b) (hρ1 : J ^ (1 / 2 : ℝ) ≤ ρ) :
    b * (1 + (ρ : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ J ^ (σ + -(1 / 4 : ℝ)) := by
  have hJh : 0 < J ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hρc : (1 + (ρ : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ J ^ (-(1 / 4 : ℝ)) := by
    calc (1 + (ρ : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (J ^ (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hJh (by linarith) (by norm_num)
      _ = J ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hJ0.le]; norm_num
  exact jp_mul hJ0 hb hρc hb0

/-- `J_- = J^{1/B}` bounds: `J_-^e ≤ J^σ` for `e ≤ 3B_s + 100`. -/
lemma sizes_Jm {J Jm B σ e : ℝ} (hB : 0 < B) (hJ1 : 1 ≤ J) (hJJ : J = Jm ^ B) (hJm1 : 1 ≤ Jm) (he : e / B ≤ σ) :
    Jm ^ e ≤ J ^ σ := by
  have hJmJ : Jm = J ^ (1 / B) := by
    rw [hJJ, ← Real.rpow_mul (by linarith), mul_one_div_cancel hB.ne', Real.rpow_one]
  rw [hJmJ, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hJ1 (by rwa [one_div_mul_eq_div])

/-- **The exponent bookkeeping of the tails.** -/
theorem tails_numbers {B Bs γ1 γ4 qm Cpr E : ℝ} (hB : 0 < B) (hBs : 0 ≤ Bs) (hσ : (3 * Bs + 100) / B ≤ 1 / 1000)
    (hγ1 : 0 < γ1) (hγ1' : γ1 ≤ 1 / 1000) (hγ4 : 0 < γ4) (hqm : 40 ≤ qm) (hC : 1 ≤ Cpr) (hE : 0 ≤ E) :
    ∃ n K : ℕ, ∃ q₁₀ : ℝ, 1 ≤ q₁₀ ∧ ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
    ∀ Jm a Λc : ℝ, J = Jm ^ B → 1 ≤ Jm → 0 ≤ a → a ≤ Jm ^ Bs → 0 ≤ Λc → Λc ≤ J ^ (241 : ℝ) →
    ∀ ρ : ℕ, J ^ (1 / 2 : ℝ) ≤ ρ → (ρ : ℝ) ≤ J ^ (1 / 2 : ℝ) + 1 →
    let KG := J ^ γ1
    let ω := J ^ (1 / 2 + γ1)
    let τ := J ^ (-2 : ℝ)
    let r₁ := J ^ (1 + γ4 / 20)
    let b := Jm ^ (25 : ℝ)
    let ε := Jm ^ (25 : ℝ) * (1 + r₁ / (Cpr * q₁ * J)) ^ (-(q₁ / 2))
    let c := Jm ^ (25 : ℝ) * (1 + (ρ : ℝ)) ^ (-(1 / 2 : ℝ))
    let v := 2 * Jm
    let W := J ^ (300 : ℝ)
    let ψ := v + v ^ 2 * (a ^ 2 * (2 * KG))
    let υ := a ^ 2 * c
    let ρ₀ := 2 * (2 : ℝ) ^ ((qm + 1) / 2) * (√54 * (Cpr * qm * J) * τ * ω) * KG
    let rG := r₁ + (K * (a * ρ + r₁) + a * ρ) + r₁
    let tG := Λc * ε + ((Λc * ε * (a * ψ) + Λc * b *
          (K * (K * W ^ (2 * K + 2) * (Λc * ε)) + Λc * ((2 * ψ * υ) ^ K * ψ))) * (Λc * b) +
        Λc * b * (a * ψ) * (Λc * ε))
    1 ≤ J ∧ 1 ≤ Cpr * qm * J ∧ ρ₀ ≤ 1 / 4 ∧ ψ * υ ≤ 1 / 4 ∧ a * (2 * ψ) ≤ W ∧ Λc * b ≤ W ∧
      Λc * (2 * KG) * (τ * ω) ≤ W ∧ n * rG + rG ≤ J ^ (1 + γ4 / 10) ∧
      n * (n * W ^ n * (tG * (τ * ω)) * (Λc * (2 * KG)) + W ^ n * tG) + Λc * ((2 * ρ₀) ^ n * (4 * KG)) ≤ J ^ (-E) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 1000 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, 4 * E + 1200 ≤ (n : ℝ) :=
    ⟨⌈4 * E⌉₊ + 1200, by push_cast; linarith [Nat.le_ceil (4 * E)]⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = E + 300 * n + 2000 := ⟨_, rfl⟩
  obtain ⟨K, hK'⟩ : ∃ K : ℕ, 10 * L + 10000 ≤ (K : ℝ) :=
    ⟨⌈10 * L⌉₊ + 10000, by push_cast; linarith [Nat.le_ceil (10 * L)]⟩
  obtain ⟨eqn, heqn⟩ : ∃ e : ℝ, e = L + 300 * (2 * K + 2) + 2000 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have heqn0 : 0 ≤ eqn := by rw [heqn]; positivity
  refine ⟨n, K, max 1 (80 * eqn / γ4), le_max_left _ _, fun q₁ hq₁ => ?_⟩
  have hq₁1 : 1 ≤ q₁ := (le_max_left _ _).trans hq₁
  have hq₁e : eqn ≤ γ4 * q₁ / 80 := by
    have := (le_max_right _ _).trans hq₁
    rw [div_le_iff₀ hγ4] at this
    linarith
  obtain ⟨C1, hC1⟩ : ∃ C : ℝ, C = 2 * (2 : ℝ) ^ ((qm + 1) / 2) * √54 * Cpr * qm := ⟨_, rfl⟩
  have hδ0 : (0 : ℝ) < δ := by rw [hδ]; norm_num
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_le_rpow 4 hδ0).and
    ((eventually_le_rpow (Cpr * q₁) (by positivity : 0 < γ4 / 40)).and ((eventually_le_rpow (4 * C1) hδ0).and
    ((eventually_le_rpow (((n : ℝ) + 1) * (2 * K + 3)) (by positivity : 0 < γ4 / 20)).and
    ((eventually_le_rpow (K : ℝ) hδ0).and (eventually_le_rpow (n : ℝ) hδ0)))))))
  refine ⟨J₀, fun J hJ Jm a Λc hJJ hJm1 ha0 ha hΛ0 hΛ ρ hρ1 hρ2 => ?_⟩
  obtain ⟨hJ1, h4, hCq, hC4, hnK, hKδ, hnδ⟩ := hJ₀ J hJ
  intro KG ω τ r₁ b ε c v W ψ υ ρ₀ rG tG
  have hJ0 : 0 < J := by linarith
  have h2 : 2 ≤ J ^ δ := by linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (3 * Bs + 100) / B := ⟨_, rfl⟩
  rw [← hσdef, ← hδ] at hσ
  have hσ0 : 0 ≤ σ := by rw [hσdef]; positivity
  have hJmσ : Jm ≤ J ^ σ := by
    have := sizes_Jm (e := 1) (σ := σ) hB hJ1 hJJ hJm1 (by rw [hσdef]; gcongr; linarith)
    rwa [Real.rpow_one] at this
  have haσ : a ≤ J ^ σ := ha.trans (sizes_Jm hB hJ1 hJJ hJm1 (by rw [hσdef]; gcongr; linarith))
  have hbσ : b ≤ J ^ σ := sizes_Jm hB hJ1 hJJ hJm1 (by rw [hσdef]; gcongr; linarith)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by linarith) _
  have hc : c ≤ J ^ (σ + -(1 / 4 : ℝ)) := sizes_c hJ0 hbσ hb0 hρ1
  obtain ⟨hψ, hψ0, hθ, hψυ, hWa, haψ⟩ := sizes_psi hJ0 hJ1 h4 hδ hσ hσ0 hγ1 (hδ ▸ hγ1') hJmσ (by linarith) haσ ha0
    rfl hc
  obtain ⟨hρ₀0, hρ₀, h2ρ₀⟩ := sizes_rho hJ0 hJ1 hC4 hδ (hδ ▸ hγ1') hC1 (by linarith) (by linarith) (qm := qm)
    (Cpr := Cpr)
  have hτω : τ * ω ≤ J ^ (-2 + (1 / 2 + γ1)) := jp_mul hJ0 le_rfl le_rfl (Real.rpow_nonneg hJ0.le _)
  have hτω1 : τ * ω ≤ J ^ (0 : ℝ) := jp_mono hJ1 hτω (by linarith)
  have hKG2 : 2 * KG ≤ J ^ (δ + γ1) := jp_mul hJ0 h2 le_rfl (by norm_num)
  have hR' : Λc * (2 * KG) ≤ J ^ (241 + (δ + γ1)) := jp_mul hJ0 hΛ hKG2 hΛ0
  have hε : ε ≤ J ^ (σ + -eqn) := by
    have h1 := far_profile_le hJ1 (by positivity : 0 < Cpr * q₁) (by linarith : 0 ≤ q₁) hCq
    have h3 : J ^ (-(γ4 * q₁ / 80)) ≤ J ^ (-eqn) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    exact jp_mul hJ0 hbσ (h1.trans h3) hb0
  have hε0 : 0 ≤ ε := mul_nonneg hb0 (Real.rpow_nonneg (by positivity) _)
  have htG : tG ≤ J ^ (-L - 50) := sizes_tG hJ0 hJ1 h2 hδ hσ (hδ ▸ hγ1') hΛ0 hΛ hε hε0 hbσ hb0 haψ
    (by positivity) hψ hψ0 hθ (by positivity) rfl hKδ heqn hK' hL0
  have htG0 : 0 ≤ tG := by positivity
  refine ⟨hJ1, ?_, hρ₀, hψυ, hWa, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul hC hqm (by norm_num) (by linarith)
    have h3 := mul_le_mul h1 hJ1 (by norm_num) (by linarith)
    linarith
  · exact jp_mono hJ1 (jp_mul hJ0 hΛ hbσ hΛ0) (by linarith)
  · exact jp_mono hJ1 (jp_mul hJ0 hR' hτω (by positivity)) (by linarith)
  · exact sizes_radius hJ0 hJ1 h2 hδ hσ hγ4 haσ ha0 rfl hρ2 hnK
  · exact sizes_final hJ0 hJ1 h4 hδ hγ1.le (hδ ▸ hγ1') htG htG0 hL hn' hE rfl hnδ hτω1 (by positivity) hR' h2ρ₀
      hρ₀0 rfl hΛ0 hΛ

end QD.M9Tails
