module

public import QD.Proofs.Continuation.OppDatum
public import QD.Proofs.Continuation.OppPair
public import QD.Proofs.Continuation.OppArith

/-!
# Existence and the Lipschitz bound of the continuation for opposite signs (proof of Proposition 5.9, Steps 1-3)

The constant is `48 B⁴` with `B = c⁻⁴ + C_seg + c⁻¹ + 1 + C_seg c₀ + C/c`, from the constants `c, C` of (5.8) and
`c₀, C_seg` of Lemma 5.10; the radius `R₀` satisfies `R₀ ≤ c⁴/4` and `4c⁻²R₀ ≤ c₀`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The constant `B` of the opposite-sign estimate. -/
noncomputable def bigB (c Cs c₀ Cy : ℝ) : ℝ :=
  (c ^ 4)⁻¹ + Cs + c⁻¹ + 1 + Cs * c₀ + Cy / c

lemma one_le_bigB {c Cs c₀ Cy : ℝ} (hc : 0 < c) (hCs : 0 ≤ Cs) (hc₀ : 0 ≤ c₀) (hCy : 0 ≤ Cy) :
    1 ≤ bigB c Cs c₀ Cy := by
  unfold bigB
  have : 0 ≤ Cs * c₀ := mul_nonneg hCs hc₀
  have : 0 ≤ Cy / c := div_nonneg hCy hc.le
  have : 0 ≤ (c ^ 4)⁻¹ := by positivity
  have : 0 ≤ c⁻¹ := by positivity
  linarith

section Spectral

variable {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ}

/-- `Υ = ι + (1 - ι)ℰ_τ` in the eigenbasis, its inverse, and `Υ ⪰ (|Δ| + τ')/(|Δ| + τ)`. -/
lemma ups_setup (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) {ρ s s' : ℝ} (hρ : 0 ≤ ρ) (hs1 : s < 1) (hss' : s ≤ s') (hs'1 : s' ≤ 1)
    (hpos : 0 < ρ + (1 - s')) :
    let e : n → ℝ := fun k => (1 - μ k + ρ) / (1 - μ k + ρ + (1 - s))
    let ι := (1 - s') / (1 - s)
    energyForm S (1 - s) ρ = (fc U fun k => (e k : ℂ)) ∧ (∀ k, ρ / (ρ + (1 - s)) ≤ e k ∧ 0 ≤ e k) ∧
      0 ≤ ι ∧ ι ≤ 1 ∧ (∀ k, 0 < ι + (1 - ι) * e k) ∧
      (∀ k, (ι + (1 - ι) * e k)⁻¹ ≤ (ρ + (1 - s)) / (ρ + (1 - s'))) ∧
      (interpUpsilon ι (energyForm S (1 - s) ρ))⁻¹ = fc U fun k => (((ι + (1 - ι) * e k)⁻¹ : ℝ) : ℂ) := by
  intro e ι
  have hτ : 0 < 1 - s := by linarith
  have hτ' : 0 ≤ 1 - s' := by linarith
  have hpos2 : 0 < ρ + (1 - s) := by linarith
  have hE : energyForm S (1 - s) ρ = fc U fun k => (e k : ℂ) := energyForm_fc hU1 hU2 hS hμ hpos2
  have he : ∀ k, ρ / (ρ + (1 - s)) ≤ e k ∧ 0 ≤ e k := fun k =>
    ⟨(energy_bounds hρ hτ.le hpos2 (hμ k).2).1, (energy_bounds hρ hτ.le hpos2 (hμ k).2).2.2⟩
  have hι0 : 0 ≤ ι := div_nonneg hτ' hτ.le
  have hι1 : ι ≤ 1 := (div_le_one hτ).2 (by linarith)
  have hlow : ∀ k, (ρ + (1 - s')) / (ρ + (1 - s)) ≤ ι + (1 - ι) * e k := fun k => by
    have h1 : ι + (1 - ι) * (ρ / (ρ + (1 - s))) = (ρ + (1 - s')) / (ρ + (1 - s)) := by
      simp only [ι]
      field_simp
      ring
    rw [← h1]
    have := mul_le_mul_of_nonneg_left (he k).1 (sub_nonneg.2 hι1)
    linarith
  have hlow0 : 0 < (ρ + (1 - s')) / (ρ + (1 - s)) := div_pos hpos hpos2
  have hΥ : interpUpsilon ι (energyForm S (1 - s) ρ) = fc U fun k => ((ι + (1 - ι) * e k : ℝ) : ℂ) := by
    rw [interpUpsilon, hE, ← fc_one hU2, fc_smul, fc_smul, fc_add]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    push_cast
    ring
  have hne : ∀ k, ((ι + (1 - ι) * e k : ℝ) : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (lt_of_lt_of_le hlow0 (hlow k)).ne'
  refine ⟨hE, he, hι0, hι1, fun k => lt_of_lt_of_le hlow0 (hlow k), fun k => ?_, ?_⟩
  · exact (inv_anti₀ hlow0 (hlow k)).trans_eq (inv_div _ _)
  · rw [hΥ, fc_inv hU1 hU2 hne]
    congr 1
    funext k
    simp

end Spectral

section Core

variable {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} {𝒬 : Matrix n n ℂ} {m₁ m₂ Δ vs : ℂ}
  {c Cy c₀ Cs R : ℝ}

/-- Existence and the Lipschitz bound for opposite signs, `s < s'`. -/
theorem opp_core (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) (hSn : ‖cplx S‖ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hCy : 0 ≤ Cy)
    (hCs : 0 ≤ Cs) (hc₀ : 0 ≤ c₀) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖ ∧
        ‖walkLambda m₁ m₂ - t * u‖ ≤ Cy * (‖Δ‖ + (1 - t) + 1 - u))
    (hR0 : 0 ≤ R) (hR : R ≤ c ^ 4 / 4) (hRc : 4 * ((c ^ 2)⁻¹ * R) ≤ c₀)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hss' : s < s') (hs'1 : s' ≤ 1) (hpos : 0 < ‖Δ‖ + (1 - s'))
    (hseg : ∀ Φ Ψ : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
        IsUnit (interpW ((1 - s') / (1 - s)) Φ Ψ) ∧
          relNorm (interpUpsilon ((1 - s') / (1 - s)) (energyForm S (1 - s) ‖Δ‖))⁻¹
            (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ ≤ ENNReal.ofReal Cs)
    (hlip : ∀ Φ Ψ Φ' Ψ' : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      ENNReal.ofReal (matOpNorm (Ψ' - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ' - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      relNorm (energyForm S (1 - s') ‖Δ‖)
          (Φ * (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ * Ψ - Φ' * (interpW ((1 - s') / (1 - s)) Φ' Ψ')⁻¹ * Ψ') ≤
        ENNReal.ofReal Cs * (relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - Φ') + ENNReal.ofReal (matOpNorm (Ψ - Ψ')))) :
    (∀ (v : n → ℂ) (X : Matrix n n ℂ),
      distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
    (∀ (v v' : n → ℂ) (X X' : Matrix n n ℂ),
      distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
      distOpp S 𝒬 (1 - s) Δ vs v' X' (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
      distOpp S 𝒬 (1 - s') Δ vs v (continuation S (s' - s) X) v' (continuation S (s' - s) X') ≤
        ENNReal.ofReal (48 * bigB c Cs c₀ Cy ^ 4) * distOpp S 𝒬 (1 - s) Δ vs v X v' X') := by
  have hρ : 0 ≤ ‖Δ‖ := norm_nonneg _
  have hs1 : s < 1 := lt_of_lt_of_le hss' hs'1
  have hτ : 0 < 1 - s := by linarith
  have hτ' : 0 ≤ 1 - s' := by linarith
  have hpos2 : 0 < ‖Δ‖ + (1 - s) := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hc4 : 0 < c ^ 4 := by positivity
  have hq0 : 0 ≤ (c ^ 2)⁻¹ := by positivity
  have hc21 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
  have hc42 : c ^ 4 ≤ c ^ 2 := by
    calc c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hc21 hc2.le
      _ = c ^ 2 := mul_one _
  have hRq : R ≤ (c ^ 2)⁻¹ * R := le_mul_of_one_le_left hR0 (one_le_inv₀ hc2 |>.2 hc21)
  have hKR : (c ^ 2)⁻¹ * R ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hc2]
    linarith
  -- nearness to the reference
  have hnear : ∀ Φ Ψ : Matrix n n ℂ, ‖Ψ - 1‖ ≤ 3 * ((c ^ 2)⁻¹ * R) →
      relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤
        ENNReal.ofReal R →
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
        (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ := by
    intro Φ Ψ h1 h2
    calc _ ≤ ENNReal.ofReal (3 * ((c ^ 2)⁻¹ * R)) + ENNReal.ofReal R :=
          add_le_add (ENNReal.ofReal_le_ofReal h1) h2
      _ = ENNReal.ofReal (3 * ((c ^ 2)⁻¹ * R) + R) := (ENNReal.ofReal_add (by positivity) hR0).symm
      _ ≤ ENNReal.ofReal c₀ := ENNReal.ofReal_le_ofReal (by linarith)
  have hW : ∀ Φ Ψ : Matrix n n ℂ, ‖Ψ - 1‖ ≤ 3 * ((c ^ 2)⁻¹ * R) →
      relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤
        ENNReal.ofReal R → IsUnit (interpW ((1 - s') / (1 - s)) Φ Ψ) := fun Φ Ψ h1 h2 =>
    (hseg Φ Ψ (hnear Φ Ψ h1 h2)).1
  have hsym1 := fun t u h1 h2 h3 h4 => (hsym t u h1 h2 h3 h4).1
  have hdat := fun (v : n → ℂ) (X : Matrix n n ℂ) hd =>
    opp_datum (𝒬 := 𝒬) (v := v) (X := X) hU1 hU2 hS hμ hSn hc hc1 hvs hlam hre hsym1 hs0 hss' hs'1 hpos hR0 hR
      hW hd
  refine ⟨fun v X hd => (hdat v X hd).2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro v v' X X' hd hd'
  have hB1 := one_le_bigB hc hCs hc₀ hCy
  have hB0 : 0 ≤ bigB c Cs c₀ Cy := zero_le_one.trans hB1
  by_cases htop : distOpp S 𝒬 (1 - s) Δ vs v X v' X' = ⊤
  · rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  obtain ⟨d3, hd30, hd3e⟩ : ∃ d3 : ℝ, 0 ≤ d3 ∧
      relNorm (energyForm S (1 - s) ‖Δ‖) (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v) -
        centredC S (1 - s) X' (transformT 𝒬 (1 - s) Δ vs v')) = ENNReal.ofReal d3 :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ENNReal.add_ne_top.1 htop).2).symm⟩
  have hd10 : 0 ≤ ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ := norm_nonneg _
  have hd20 : 0 ≤ (1 - s + ‖Δ‖) * ‖X - X'‖ := mul_nonneg (by linarith) (norm_nonneg _)
  -- the data
  obtain ⟨hTu, hTn, hTi, hPu, hPn, hPi, hΨ, hdC, hWu, -, hCeq, hYeq, hXn, hA, hB⟩ := hdat v X hd
  obtain ⟨hTu₂, hTn₂, hTi₂, hPu₂, hPn₂, hPi₂, hΨ₂, hdC₂, hWu₂, -, hCeq₂, hYeq₂, -, -, hB₂⟩ := hdat v' X' hd'
  have hN := hnear _ _ hΨ hdC
  have hN₂ := hnear _ _ hΨ₂ hdC₂
  -- the spectral setup
  obtain ⟨hE, he, hι0, hι1, hυ, hυr, hΥi⟩ := ups_setup hU1 hU2 hS hμ hρ hs1 hss'.le hs'1 hpos
  have hE' := energyForm_fc hU1 hU2 hS hμ hpos
  have hr0 : 0 ≤ (‖Δ‖ + (1 - s)) / (‖Δ‖ + (1 - s')) := div_nonneg hpos2.le hpos.le
  have hθ := div_add_mem hρ hτ'
  -- the transforms
  have hκ := kappa_le hc hvs hlam hre hsym1 hτ.le (by linarith) hpos2
  have hκs := (kappa_sub_le (τ := 1 - s) (τ' := 1 - s') hc hvs hlam hre hsym1 hτ' (by linarith) (by linarith)
    hpos).trans
    (mul_le_mul_of_nonneg_left (le_sqrt_self hθ.1 hθ.2) (by positivity))
  have hD₂n := (distOpp_parts hR0 hd').1
  have hDD : ‖Matrix.diagonal (fun x => v x - vs) * 𝒬 - Matrix.diagonal (fun x => v' x - vs) * 𝒬‖ ≤
      ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ := by
    rw [← Matrix.sub_mul, Matrix.diagonal_sub]
    exact le_of_eq (by congr 3; funext x; ring)
  obtain ⟨hTT, hPP, hΨΨ, hAA, hBB⟩ := opp_trans_diff hSn hκ hκs hDD hD₂n hKR hTu hTu₂ hTi hTi₂ hTn₂ hPu hPu₂ hPi
    hPi₂ hPn
  -- the comparison matrices with the transforms kept
  have hGG := (hlip _ _ _ _ hN hN₂).trans (mul_le_mul' le_rfl (add_le_add hd3e.le (ENNReal.ofReal_le_ofReal hΨΨ)))
  rw [← ENNReal.ofReal_add hd30 (by positivity), ← ENNReal.ofReal_mul hCs] at hGG
  have hNs : ENNReal.ofReal (matOpNorm ((1 : Matrix n n ℂ) - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
      ((1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) -
        (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ := by
    rw [sub_self, sub_self, QD.Lib.Transforms.relNorm_zero, show matOpNorm (0 : Matrix n n ℂ) = ‖(0 : Matrix n n ℂ)‖ from rfl,
      norm_zero, ENNReal.ofReal_zero, add_zero]
    positivity
  have hG₂ := QD.Lib.RelNorm.relNorm_add_le (energyForm S (1 - s') ‖Δ‖) _ _ |>.trans
    (add_le_add ((hlip _ _ _ _ hN₂ hNs).trans (mul_le_mul' le_rfl ((add_comm _ _).le.trans hN₂)))
      (gRef_relNorm hU1 hU2 hS hμ hc hCy hρ hsym hs0 hs1 hss'.le hs'1 hpos))
  rw [sub_add_cancel, ← ENNReal.ofReal_mul hCs, ← ENNReal.ofReal_add (mul_nonneg hCs hc₀) (div_nonneg hCy hc.le)]
    at hG₂
  rw [hE'] at hGG hG₂
  rw [hE] at hd3e
  have hpair := opp_pair_mats (X := X) (X₂ := X') hU1 hU2 (fun k => (he k).2) hι0 hι1 hCs hr0 hυ hυr hθ.1
    (fun k => (energy_bounds hρ hτ' hpos (hμ k).2).1) (fun k => (energy_bounds hρ hτ' hpos (hμ k).2).2.1) hq0
    (by positivity) hd10 hd30 (by positivity : (0 : ℝ) ≤ 2 * (c ^ 4)⁻¹ * R) (by positivity)
    (add_nonneg (mul_nonneg hCs hc₀) (div_nonneg hCy hc.le)) hWu hWu₂ (by rw [← hΥi]; exact (hseg _ _ hN).2)
    (by rw [← hΥi]; exact (hseg _ _ hN₂).2) hΨΨ hd3e.le hTn₂ hPn hPn₂ hTT hPP hA hB hB₂ hAA hBB hGG hG₂
  -- the constants
  have hq4 : (c ^ 2)⁻¹ ≤ (c ^ 4)⁻¹ := inv_anti₀ hc4 hc42
  have hBdef : bigB c Cs c₀ Cy = (c ^ 4)⁻¹ + Cs + c⁻¹ + 1 + Cs * c₀ + Cy / c := rfl
  have hci : 0 ≤ c⁻¹ := by positivity
  have hCyc : 0 ≤ Cy / c := div_nonneg hCy hc.le
  have hCsc : 0 ≤ Cs * c₀ := mul_nonneg hCs hc₀
  have hq4B : (c ^ 4)⁻¹ ≤ bigB c Cs c₀ Cy := by linarith
  have hCsB : Cs ≤ bigB c Cs c₀ Cy := by linarith
  have hlgB : Cs * c₀ + Cy / c ≤ bigB c Cs c₀ Cy := by linarith
  have hR1 : R ≤ 1 := hR.trans (by have := pow_le_one₀ hc.le hc1 (n := 4); linarith)
  have hK1 : 2 * (c ^ 4)⁻¹ * R ≤ 1 / 2 := by
    have hc4' : c ^ 4 ≠ 0 := hc4.ne'
    calc 2 * (c ^ 4)⁻¹ * R ≤ 2 * (c ^ 4)⁻¹ * (c ^ 4 / 4) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hrr : (1 - s' + ‖Δ‖) * ((‖Δ‖ + (1 - s)) / (‖Δ‖ + (1 - s'))) = ‖Δ‖ + (1 - s) := by
    have : ‖Δ‖ + (1 - s') ≠ 0 := hpos.ne'
    field_simp
    ring
  have hb := arith_Y (d2 := (1 - s + ‖Δ‖) * ‖X - X'‖) hrr (by linarith) hpair.1 hq0 (hq4.trans hq4B) hCs hCsB hB1
    (mul_nonneg (norm_nonneg _) hpos2.le) (hXn.trans (by linarith)) hd10 (le_of_eq (by ring)) hd20 hd30
  have hb' : (1 - s' + ‖Δ‖) * ‖continuation S (s' - s) X - continuation S (s' - s) X'‖ ≤
      20 * bigB c Cs c₀ Cy ^ 4 * (‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ + (1 - s + ‖Δ‖) * ‖X - X'‖ + d3) := by
    rw [hYeq, hYeq₂]
    exact hb
  have hC := hpair.2.trans (ENNReal.ofReal_le_ofReal (arith_C (d2 := (1 - s + ‖Δ‖) * ‖X - X'‖)
    (by positivity) hK1 hCs hCsB hq0 (hq4.trans hq4B) (by positivity) hq4B
    (add_nonneg hCsc hCyc) hlgB hB1 hd10 hd20 hd30))
  have hC' : relNorm (energyForm S (1 - s') ‖Δ‖)
      (centredC S (1 - s') (continuation S (s' - s) X) (transformT 𝒬 (1 - s') Δ vs v) -
        centredC S (1 - s') (continuation S (s' - s) X') (transformT 𝒬 (1 - s') Δ vs v')) ≤
      ENNReal.ofReal (24 * bigB c Cs c₀ Cy ^ 4 *
        (‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ + (1 - s + ‖Δ‖) * ‖X - X'‖ + d3)) := by
    rw [hCeq, hCeq₂, hE']
    exact hC
  have hR' : distOpp S 𝒬 (1 - s) Δ vs v X v' X' = ENNReal.ofReal ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ +
      ENNReal.ofReal ((1 - s + ‖Δ‖) * ‖X - X'‖) + ENNReal.ofReal d3 := by
    rw [← hd3e, ← hE]
    rfl
  rw [hR']
  exact arith_assemble hd10 hd20 hd30 (one_le_pow₀ hB1) hb' hC'

/-- The continuation over a vanishing time is the identity. -/
lemma continuation_self (S : Matrix n n ℝ) (s : ℝ) (X : Matrix n n ℂ) : continuation S (s - s) X = X := by
  rw [continuation, sub_self, Complex.ofReal_zero, zero_smul, sub_zero, inv_one, Matrix.one_mul]

/-- Existence and the Lipschitz bound for opposite signs, `s ≤ s'`. -/
theorem opp_stab (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) (hSn : ‖cplx S‖ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hCy : 0 ≤ Cy)
    (hCs : 0 ≤ Cs) (hc₀ : 0 ≤ c₀) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖ ∧
        ‖walkLambda m₁ m₂ - t * u‖ ≤ Cy * (‖Δ‖ + (1 - t) + 1 - u))
    (hR0 : 0 ≤ R) (hR : R ≤ c ^ 4 / 4) (hRc : 4 * ((c ^ 2)⁻¹ * R) ≤ c₀)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hss' : s ≤ s') (hs'1 : s' ≤ 1) (hpos : 0 < ‖Δ‖ + (1 - s'))
    (hseg : s < 1 → ∀ Φ Ψ : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
        IsUnit (interpW ((1 - s') / (1 - s)) Φ Ψ) ∧
          relNorm (interpUpsilon ((1 - s') / (1 - s)) (energyForm S (1 - s) ‖Δ‖))⁻¹
            (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ ≤ ENNReal.ofReal Cs)
    (hlip : s < 1 → ∀ Φ Ψ Φ' Ψ' : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      ENNReal.ofReal (matOpNorm (Ψ' - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ' - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      relNorm (energyForm S (1 - s') ‖Δ‖)
          (Φ * (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ * Ψ - Φ' * (interpW ((1 - s') / (1 - s)) Φ' Ψ')⁻¹ * Ψ') ≤
        ENNReal.ofReal Cs * (relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - Φ') + ENNReal.ofReal (matOpNorm (Ψ - Ψ')))) :
    (∀ (v : n → ℂ) (X : Matrix n n ℂ),
      distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
    (∀ (v v' : n → ℂ) (X X' : Matrix n n ℂ),
      distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
      distOpp S 𝒬 (1 - s) Δ vs v' X' (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
      distOpp S 𝒬 (1 - s') Δ vs v (continuation S (s' - s) X) v' (continuation S (s' - s) X') ≤
        ENNReal.ofReal (48 * bigB c Cs c₀ Cy ^ 4) * distOpp S 𝒬 (1 - s) Δ vs v X v' X') := by
  rcases hss'.lt_or_eq with h | h
  · have hs1 : s < 1 := lt_of_lt_of_le h hs'1
    exact opp_core hU1 hU2 hS hμ hSn hc hc1 hCy hCs hc₀ hvs hlam hre hsym hR0 hR hRc hs0 h hs'1 hpos (hseg hs1)
      (hlip hs1)
  · subst h
    refine ⟨fun v X _ => ?_, fun v v' X X' _ _ => ?_⟩
    · rw [sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
      exact isUnit_one
    · rw [continuation_self, continuation_self]
      have hB1 := one_le_bigB hc hCs hc₀ hCy
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (48 * bigB c Cs c₀ Cy ^ 4) := by
        rw [ENNReal.one_le_ofReal]
        nlinarith [one_le_pow₀ (n := 4) hB1]
      calc _ = 1 * distOpp S 𝒬 (1 - s) Δ vs v X v' X' := (one_mul _).symm
        _ ≤ _ := mul_le_mul' h1 le_rfl

end Core

end QD.Continuation
