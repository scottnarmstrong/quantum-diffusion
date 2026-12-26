module

public import QD.Proofs.Blocks.Glue8

/-!
# Proposition 21.1, glue: the conclusion on the three events

Deterministic: on the event of Proposition 21.4 (list `[window]`, tests `Lf`), the event of Proposition 20.1 (list
`L ++ [window]`, time
`T + 1`, `νt = β/4`, `ε = β`, `m = 0`, `N = 10`) and the resolvent event `ResGood` (`K = r^{β/400}` on
`[(a₀+a)/2, (b+b₀)/2]`), for `r` past the thresholds, the assertion of (21.1) holds: clause 1 and the boundary blocks
from Proposition 21.4, then `block_final` with `δ' = r^{-2+β/2}`, the mesh point `q_k` nearest to `q`, the Hölder pair of
Proposition 17.2
for the measurability of the weight.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral QD.Lib.DMGood
open scoped ContDiff Matrix

namespace QD.Blocks

/-- **The conclusion on the events** (deterministic). -/
theorem det_step (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hFrz : QD.Freeze.Stmt)
    {μc : Measure Cond} {M : ℕ} {B σ β a₀ b₀ a b T Csupp Lb Cχ Cd gap margin : ℝ} {L : List (ℝ → ℝ)}
    {Lf : List (R3 → ℝ)} {r : ℕ} {Hm : Mat M} {aH : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρH : ℝ → ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (ha : a₀ < a) (hab : a ≤ b) (hb : b < b₀)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hσ : 0 < σ) (hB : 1 < B) (hB0 : 0 ≤ B) (hbeta : BetaChoice B σ β)
    (hT : 0 < T) (hCs : 0 < Csupp) (hM1 : 1 ≤ M)
    (hLs : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ) (hLb : 0 ≤ Lb)
    (hLbd : ∀ χ ∈ L, tsupport χ ⊆ Set.Icc (-Lb) Lb ∧ (∀ θ, |χ θ| ≤ Cχ) ∧ ∀ θ, |deriv χ θ| ≤ Cd)
    (hgap0 : 0 < gap) (hgapa : gap ≤ (a - a₀) / 4) (hgapb : gap ≤ (b₀ - b) / 4)
    (hma : margin ≤ (a₀ + 2) / 2) (hmb : margin ≤ (2 - b₀) / 2)
    (hrpos : 0 < r) (hr1 : (1 : ℝ) ≤ r) (hrJ : lengthJ M B 0 ^ (200 : ℝ) ≤ r)
    (hr4 : 1 / gap ≤ (r : ℝ) ^ (2 - β / 2)) (hr5 : 4 * Csupp ≤ (r : ℝ) ^ (2 * β))
    (hr6 : 2 * (1 + Csupp) ≤ (r : ℝ) ^ β) (hr7 : cCore Lb Cχ Cd (cE2 T) ≤ (r : ℝ) ^ (β / 48))
    (hr8 : T ≤ (r : ℝ) ^ (40 * β))
    (hLf : Lf = testList ((r : ℝ) ^ (2 * β)) ((r : ℝ) ^ (-10 : ℝ)) ((r : ℝ) ^ (β / 80)))
    (haHc : ContinuousOn aH (Set.Icc a₀ b₀)) (hρc : ContinuousOn ρH (Set.Icc a₀ b₀))
    (hlimH : ∀ E ∈ Set.Icc a₀ b₀, IsCoeffLimit μc M B E (aH E) (ρH E))
    (huM : ∀ E ∈ Set.Icc a₀ b₀ ∩ Set.Icc a₀ b₀, ∀ (a a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ ρ' : ℝ),
      IsCoeffLimit μc M B E a ρ → IsCoeffLimit μc M B E a' ρ' → a = a' ∧ ρ = ρ')
    (hgood : ∀ s ∈ Set.Icc a b, ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM →
      GoodDM (diffusionMatrixOf (vStarReal s) ρM aM))
    (hNw : (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ →
      ∀ j : ℕ, IsLevelOf M B r j →
      let J := lengthJ M B j
      ∀ E ∈ Set.Icc a b,
        (∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM) ∧
        ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B E aM ρM →
        ∀ δ : ℝ, J ^ (-σ) ≤ (r : ℝ) ^ 2 * δ → (r : ℝ) ^ 2 * δ ≤ J ^ σ →
        ∀ t : ℝ, |t| ≤ J ^ σ →
        ∀ χ₁ ∈ [window], ∀ χ₂ ∈ [window], ∀ f ∈ (fun _ => (1 : ℝ)) :: Lf,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          let T : Hil M →L[ℂ] Hil M := Φ (filterFn χ₁ E δ) ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
            siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
              Φ (filterFn χ₂ E δ)
          let g : ℝ → ℂ := fun s =>
            star (fourierR (fun θ => (χ₁ θ : ℂ)) s) * fourierR (fun θ => (χ₂ θ : ℂ)) s *
              (heatFlow (diffusionMatrixOf (vStarReal E) ρM aM) f |t - s / ((r : ℝ) ^ 2 * δ)|
                ((r : ℝ)⁻¹ • Site.toE x) : ℂ)
          Integrable g ∧
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            matOpNorm (siteBlock M T x y -
                ((δ / (2 * Real.pi ^ 2) : ℝ) * ∫ s, g s) • ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤
              δ * J ^ (-(150 * σ)))
    (hTw : (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ →
      ∀ χ₁ ∈ L ++ [window], ∀ χ₂ ∈ L ++ [window], ∀ E δ : ℝ, IsAdmissibleCenter margin χ₁ E δ →
        IsAdmissibleCenter margin χ₂ E δ → (r : ℝ) ^ (-2 : ℝ) ≤ δ → δ ≤ 1 →
      ∀ x₀ y₀ : Site, Site.norm x₀ ≤ Csupp * r → Site.norm y₀ ≤ Csupp * r →
        (∀ t t' : ℝ, |t| ≤ T + 1 → |t'| ≤ T + 1 → |t - t'| ≤ (r : ℝ) ^ (-(β / 4)) → ∀ q : R3,
          ‖q‖ ≤ (r : ℝ) ^ (β / 4 / 20) →
          matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x₀ y₀) ≤
            (r : ℝ) ^ (-(β / 4 / 3))) ∧
        ∀ t : ℝ, |t| ≤ T + 1 → ∀ χ ∈ [χ₁, χ₂],
          let a : Site → ℝ := fun x =>
            if (r : ℝ) ^ (1 + β) < Site.norm (x - x₀) then
              (1 + Site.norm (x - x₀) / r) ^ (0 : ℝ) *
                hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn χ E δ)) x x₀) ^ 2
            else 0
          Summable a ∧ ∑' x, a x ≤ δ * (r : ℝ) ^ (-10 : ℝ))
    (hRw : ResGood ((a₀ + a) / 2) ((b + b₀) / 2) ((r : ℝ) ^ (β / 400)) Csupp M r Hm) :
    (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp Hm).closure Φ →
      (∀ s ∈ Set.Icc a b, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM) ∧
      (∀ s ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        ∃ B : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y B) ∧
      ∀ DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ s ∈ Set.Icc a b, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
          IsCoeffLimit μc M B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM) →
      ∀ Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ,
        (∀ s ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          IsBoundaryBlock Φ s x y (Gb s x y)) →
      ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ E δ : ℝ, IsBlocksAdmissible (Set.Icc a b) β r χ₁ χ₂ E δ →
      ∀ t : ℝ, |t| ≤ T → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ (β / 80) →
      ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        let g : ℝ → Matrix (Fin M) (Fin M) ℂ := fun s =>
          ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
            ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))
        (∀ o o' : Fin M, Integrable fun s => g s o o') ∧
        matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
            (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
              Matrix.of fun o o' => ∫ s, g s o o') ≤
          δ * (r : ℝ) ^ (-(β / 16)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨hδ'0, hrr, hδ'gap, hδ'1, hδ'r2⟩ := delta_facts hr1 hβ0 hβ1 hgap0 hr4
  set δ' := (r : ℝ) ^ (-2 + β / 2) with hδ'def
  have admW : ∀ s ∈ Set.Icc a b, IsAdmissibleCenter margin window s δ' := fun s hs =>
    isAdmissibleCenter_of (lo := a - gap) (hi := b + gap) (by linarith) (by linarith) (window_mem hs hδ'0 hδ'gap)
  refine ⟨hNw.1, fun Φ hΦ => ?_⟩
  obtain ⟨j, hj⟩ := exists_isLevelOf hM1 hB hrJ
  obtain ⟨hJ40, hJσ1, hJ150⟩ := level_facts hB0 hbeta hσ hr1 hj
  have hNΦ := hNw.2 Φ hΦ j hj
  have hTΦ := hTw.2 Φ hΦ
  have hJσ0 : 0 ≤ lengthJ M B j ^ σ := Real.rpow_nonneg (by linarith [one_le_lengthJ (M := M) hB0 j]) σ
  have hz600 : ((r : ℝ) ^ (β / 1200)) ^ 600 = (r : ℝ) ^ (β / 2) := z_pow' 600 (by ring)
  have hrβ2 : (r : ℝ) ^ (β / 2) ≤ (r : ℝ) ^ (40 * β) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hδlo : lengthJ M B j ^ (-σ) ≤ (r : ℝ) ^ 2 * δ' := by
    rw [hrr, hz600]
    exact hJσ1.trans (Real.one_le_rpow hr1 (by positivity))
  have hδhi : (r : ℝ) ^ 2 * δ' ≤ lengthJ M B j ^ σ := by
    rw [hrr, hz600]
    exact hrβ2.trans hJ40
  have hTJ : T ≤ lengthJ M B j ^ σ := hr8.trans hJ40
  refine ⟨fun s hs => (hNΦ s hs).1, fun s hs x y hx hy => ?_, ?_⟩
  · obtain ⟨aM, ρM, hlim⟩ := (hNΦ s hs).1
    obtain ⟨-, Bxy, -, hBxy, -, -⟩ := (hNΦ s hs).2 aM ρM hlim δ' hδlo hδhi 0 (by rw [abs_zero]; exact hJσ0)
      window (List.mem_singleton_self _) window (List.mem_singleton_self _) (fun _ => 1) List.mem_cons_self x y hx hy
    exact ⟨Bxy, hBxy⟩
  intro DM hDM Gb hGb χ₁ hχ₁ χ₂ hχ₂ E δ hadm t ht q hq x y hx hy
  have admχ : ∀ χ, (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) → IsAdmissibleCenter margin χ E δ := fun χ hθ =>
    isAdmissibleCenter_of (lo := a) (hi := b) (by linarith) (by linarith) hθ
  have hδr2 : (r : ℝ) ^ (-2 : ℝ) ≤ δ := (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)).trans hadm.1
  have htT : |t| ≤ T + 1 := by linarith
  exact det_datum hAlg hMeas hFrz hΦ ha hab hb hrpos hr1 hβ0 hβ1 hT hCs hLs hLb hLbd hgapa hgapb hδ'def hδ'gap hr5 hr6
    hr7 hLf haHc hρc hlimH huM hgood hRw hJ150 hDM hχ₁ hχ₂ hadm ht hq hx hy
    (fun s hs => ⟨hGb s hs x y hx hy, hGb s hs y x hy hx⟩)
    (fun s hs aM ρM hlim f hf => (hNΦ s hs).2 aM ρM hlim δ' hδlo hδhi t (ht.trans hTJ) window
      (List.mem_singleton_self _) window (List.mem_singleton_self _) f hf x y hx hy)
    (hTΦ χ₁ (List.mem_append_left _ hχ₁) χ₂ (List.mem_append_left _ hχ₂) E δ
      (admχ χ₁ fun θ hθ => hadm.2.2 θ (Set.mem_union_left _ hθ))
      (admχ χ₂ fun θ hθ => hadm.2.2 θ (Set.mem_union_right _ hθ)) hδr2 hadm.2.1 x y hx hy).1
    (fun s hs => (hTΦ window (List.mem_append_right _ (List.mem_singleton_self _)) window
      (List.mem_append_right _ (List.mem_singleton_self _)) s δ' (admW s hs) (admW s hs) hδ'r2 hδ'1 x x hx hx).2 t
      htT window List.mem_cons_self)
    (fun s hs => (hTΦ window (List.mem_append_right _ (List.mem_singleton_self _)) window
      (List.mem_append_right _ (List.mem_singleton_self _)) s δ' (admW s hs) (admW s hs) hδ'r2 hδ'1 y y hy hy).2 t
      htT window List.mem_cons_self)

end QD.Blocks
