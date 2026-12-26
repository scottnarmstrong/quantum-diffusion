module

public import QD.Proofs.Blocks.Core5
public import QD.Proofs.Blocks.Num
public import QD.Proofs.Blocks.Glue3

/-!
# Proposition 21.1, glue: the conclusion at one datum

`core_block` with the scale `z = r^{β/1200}`: `K = z³`, `R = z³⁰⁰`, `εi = z⁻¹⁰⁰`, `sfar = εN = z⁻²⁰⁰`, `ρ = z²⁴⁰⁰`,
`Qb = z¹⁵`, `r²δ' = z⁶⁰⁰`, `δ' ≤ δ z⁻⁶⁰⁰`, `h ≤ z⁻³⁰⁰⁰`; `coreBnd_le` and `errE2_le` give `δ z⁻⁷⁵ = δ r^{-β/16}`. The entries
of `[Im G]_{xy}` are bounded on `[a, b]` by `energy_bound` at basis vectors, which gives the integrability of the integrand.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.DMGood
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace ContDiff

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma z_pow_eq {r : ℕ} {β : ℝ} (n : ℕ) : ((r : ℝ) ^ (β / 1200)) ^ n = (r : ℝ) ^ ((n : ℝ) * β / 1200) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r)]
  ring_nf

/-- **The conclusion of (21.1) at one datum**, on the events. -/
theorem block_final (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hFrz : QD.Freeze.Stmt)
    {H : Mat M} (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {a' b' a b Csupp β : ℝ} {r : ℕ} (hr : 0 < r) (hβ : 0 < β)
    (hres : ResGood a' b' (((r : ℝ) ^ (β / 1200)) ^ 3) Csupp M r H)
    {x y : Site} (hx : Site.norm x ≤ Csupp * r) (hy : Site.norm y ≤ Csupp * r)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁c : HasCompactSupport χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₂c : HasCompactSupport χ₂) {Cχ Cd L T : ℝ} (hL0 : 0 ≤ L) (hT : 0 ≤ T)
    (hC₁ : ∀ θ, |χ₁ θ| ≤ Cχ) (hC₂ : ∀ θ, |χ₂ θ| ≤ Cχ) (hD₁ : ∀ θ, |deriv χ₁ θ| ≤ Cd) (hD₂ : ∀ θ, |deriv χ₂ θ| ≤ Cd)
    (hL₁ : tsupport χ₁ ⊆ Set.Icc (-L) L) (hL₂ : tsupport χ₂ ⊆ Set.Icc (-L) L)
    (hbig : cCore L Cχ Cd (cE2 T) ≤ ((r : ℝ) ^ (β / 1200)) ^ 25)
    {E δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hδδ' : δ' ≤ δ / ((r : ℝ) ^ (β / 1200)) ^ 600)
    (hadm : ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ Set.Icc a b)
    (ha : a' + δ' ≤ a) (hb : b + 2 * δ' ≤ b') (hab : a ≤ b)
    {q : R3} {t : ℝ}
    (hinc : ∀ t', |t - t'| ≤ ((r : ℝ) ^ (β / 1200)) ^ 300 / ((r : ℝ) ^ 2 * δ') →
      matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x y) ≤
        1 / ((r : ℝ) ^ (β / 1200)) ^ 100)
    {DM aH : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρH : ℝ → ℝ}
    (haH : ContinuousOn aH (Set.Icc a b)) (hρH : ContinuousOn ρH (Set.Icc a b))
    (hDMeq : ∀ s ∈ Set.Icc a b, DM s = diffusionMatrixOf (vStarReal s) (ρH s) (aH s))
    {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {h Rf : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hhz : h ≤ 1 / ((r : ℝ) ^ (β / 1200)) ^ 3000)
    (hrr : (r : ℝ) ^ 2 * δ' = ((r : ℝ) ^ (β / 1200)) ^ 600) (ht : |t| ≤ T)
    {qk : R3} (hq : ‖q - qk‖ ≤ h) (hQ : ‖q‖ ≤ ((r : ℝ) ^ (β / 1200)) ^ 15)
    (hux : ‖(r : ℝ)⁻¹ • Site.toE x‖ ≤ ((r : ℝ) ^ (β / 1200)) ^ 2400 / 4)
    (hRfar : Rf + Csupp * r ≤ r * ((r : ℝ) ^ (β / 1200)) ^ 2400 / 2)
    (hDM : ∀ s ∈ Set.Icc a b, GoodDM (DM s))
    (hGb : ∀ s ∈ Set.Icc a b, IsBoundaryBlock Φ s x y (Gb s x y) ∧ IsBoundaryBlock Φ s y x (Gb s y x))
    (hN : ∀ s ∈ Set.Icc a b, ∀ f ∈ [(fun _ => (1 : ℝ)), cosTest zeta (((r : ℝ) ^ (β / 1200)) ^ 2400) qk,
        sinTest zeta (((r : ℝ) ^ (β / 1200)) ^ 2400) qk],
      Integrable (gNar (DM s) f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x)) ∧
      ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y Bxy ∧ IsBoundaryBlock Φ s y x Byx ∧
        matOpNorm (siteBlock M (Φ (filterFn window s δ') ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
            siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
              Φ (filterFn window s δ')) x y -
          (((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
            ∫ s', gNar (DM s) f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x) s') •
            ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ' * (1 / ((r : ℝ) ^ (β / 1200)) ^ 200))
    (hsx : ∀ s ∈ Set.Icc a b, Summable (fun z => if Rf < Site.norm (z - x) then
        (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ∧
      ∑' z, (if Rf < Site.norm (z - x) then (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ≤
        δ' * (1 / ((r : ℝ) ^ (β / 1200)) ^ 200))
    (hsy : ∀ s ∈ Set.Icc a b, Summable (fun z => if Rf < Site.norm (z - y) then
        (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ∧
      ∑' z, (if Rf < Site.norm (z - y) then (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ≤
        δ' * (1 / ((r : ℝ) ^ (β / 1200)) ^ 200)) :
    let g : ℝ → Matrix (Fin M) (Fin M) ℂ := fun s =>
      ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
        ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))
    (∀ o o' : Fin M, Integrable fun s => g s o o') ∧
    matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
        (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
          Matrix.of fun o o' => ∫ s, g s o o') ≤ δ * (r : ℝ) ^ (-(β / 16)) := by
  intro g
  set z : ℝ := (r : ℝ) ^ (β / 1200) with hzdef
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hz : 1 ≤ z := Real.one_le_rpow hr1 (by positivity)
  have hz0 : 0 < z := by linarith
  have hK : 0 ≤ z ^ 3 := by positivity
  have hρ : 0 < z ^ 2400 := by positivity
  have hrr1 : 1 ≤ (r : ℝ) ^ 2 * δ' := by rw [hrr]; exact one_le_pow₀ hz
  have hsfar : (0 : ℝ) ≤ 1 / z ^ 200 := by positivity
  have hδδ'' : δ' ≤ δ := hδδ'.trans (div_le_self hδ.le (one_le_pow₀ hz))
  -- the entries of `[Im G]_{xy}` on `[a, b]`
  have hbd : ∀ s ∈ Set.Icc a b, ∀ o o', ‖((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)) o o'‖ ≤
      2 * Real.pi ^ 2 / sF * (2 * z ^ 3 + 1 / z ^ 200) := fun s hs =>
    entry_le_of_form fun u v hu hv => (energy_bound hAlg hMeas hΦ hr hK hres hx hy u v hu hv hs hδ' ha hb hρ hh hh1
      hrr1 ht (hDM s hs) hq hQ hux hRfar (hGb s hs).1 (hGb s hs).2 (hN s hs) (hsx s hs) (hsy s hs) hsfar).1
  have hCχ₁ : ∀ θ, |χ₁ θ| ≤ Cχ := hC₁
  have hg : ∀ o o', Integrable fun s => g s o o' := fun o o' =>
    integrable_g hAlg hΦ hχ₁.continuous hχ₂.continuous hCχ₁ hC₂ hδ hadm haH hρH hDMeq hDM hGb hbd o o'
  refine ⟨hg, ?_⟩
  have hR : (0 : ℝ) < z ^ 300 := by positivity
  have hεi : (0 : ℝ) ≤ 1 / z ^ 100 := by positivity
  have he := errE2_le (sfar := 1 / z ^ 200) (εN := 1 / z ^ 200) hz le_rfl hh.le hhz rfl rfl le_rfl rfl hrr hT
  have hcore := coreBnd_le (εi := 1 / z ^ 100) hz hδ hδ' hδδ' rfl le_rfl rfl hL0 he hbig
  have hfin : δ * (1 / z ^ 75) = δ * (r : ℝ) ^ (-(β / 16)) := by
    rw [hzdef, z_pow_eq, one_div, ← Real.rpow_neg (Nat.cast_nonneg r)]
    congr 2
    push_cast
    ring
  refine core_block hAlg hMeas hFrz hΦ hr hK hres hx hy hχ₁ hχ₁c hχ₂ hχ₂c hL0 hC₁ hC₂ hD₁ hD₂ hL₁ hL₂ hδ' hδδ''
    hadm ha hb hab hR hεi hinc hg (fun s => rfl) hρ hh hh1 hrr1 ht hq hQ hux hRfar hsfar hDM hGb hN hsx hsy
    (by positivity) (hcore.trans hfin.le)

end QD.Blocks
