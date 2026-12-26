module

public import QD.Proofs.Blocks.Glue7

/-!
# Proposition 21.1, glue: the conclusion at one datum, from the events

`block_final` with `δ' = r^{-2+β/2}`, the mesh point `q_k` nearest to `q`, the Hölder pair `(aH, ρH)` of Proposition 17.2
(identified
with the pair of `DM` by uniqueness), the narrow clauses at `δ'` (tests `1`, `ζcos`, `ζsin` at `q_k`, which lie in `Lf`),
the increments and far sums of Proposition 20.1, and the resolvent event with `K = r^{β/400} = z³`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral QD.Lib.DMGood
open scoped ContDiff Matrix

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- **The conclusion at one datum** (deterministic), from the clauses of the events. -/
theorem det_datum (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hFrz : QD.Freeze.Stmt)
    {Hm : Mat M} (hΦ : IsBorelCalculus (hamOp Hm).closure Φ)
    {μc : Measure Cond} {B a₀ b₀ a b T Csupp Lb Cχ Cd β gap εJ δ' : ℝ} {L : List (ℝ → ℝ)} {Lf : List (R3 → ℝ)}
    {r : ℕ} {aH : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρH : ℝ → ℝ}
    (ha : a₀ < a) (hab : a ≤ b) (hb : b < b₀) (hrpos : 0 < r) (hr1 : (1 : ℝ) ≤ r) (hβ0 : 0 < β) (hβ1 : β < 1 / 10)
    (hT : 0 < T) (hCs : 0 < Csupp)
    (hLs : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ) (hLb : 0 ≤ Lb)
    (hLbd : ∀ χ ∈ L, tsupport χ ⊆ Set.Icc (-Lb) Lb ∧ (∀ θ, |χ θ| ≤ Cχ) ∧ ∀ θ, |deriv χ θ| ≤ Cd)
    (hgapa : gap ≤ (a - a₀) / 4) (hgapb : gap ≤ (b₀ - b) / 4)
    (hδ'def : δ' = (r : ℝ) ^ (-2 + β / 2)) (hδ'gap : δ' ≤ gap)
    (hr5 : 4 * Csupp ≤ (r : ℝ) ^ (2 * β)) (hr6 : 2 * (1 + Csupp) ≤ (r : ℝ) ^ β)
    (hr7 : cCore Lb Cχ Cd (cE2 T) ≤ (r : ℝ) ^ (β / 48))
    (hLf : Lf = testList ((r : ℝ) ^ (2 * β)) ((r : ℝ) ^ (-10 : ℝ)) ((r : ℝ) ^ (β / 80)))
    (haHc : ContinuousOn aH (Set.Icc a₀ b₀)) (hρc : ContinuousOn ρH (Set.Icc a₀ b₀))
    (hlimH : ∀ E ∈ Set.Icc a₀ b₀, IsCoeffLimit μc M B E (aH E) (ρH E))
    (huM : ∀ E ∈ Set.Icc a₀ b₀ ∩ Set.Icc a₀ b₀, ∀ (a a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ ρ' : ℝ),
      IsCoeffLimit μc M B E a ρ → IsCoeffLimit μc M B E a' ρ' → a = a' ∧ ρ = ρ')
    (hgood : ∀ s ∈ Set.Icc a b, ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM →
      GoodDM (diffusionMatrixOf (vStarReal s) ρM aM))
    (hres : ResGood ((a₀ + a) / 2) ((b + b₀) / 2) ((r : ℝ) ^ (β / 400)) Csupp M r Hm)
    (hεJ : εJ ≤ (r : ℝ) ^ (-(β / 6)))
    {DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hDM : ∀ s ∈ Set.Icc a b, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
      IsCoeffLimit μc M B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM)
    {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : χ₁ ∈ L) (hχ₂ : χ₂ ∈ L) {E δ : ℝ} (hadm : IsBlocksAdmissible (Set.Icc a b) β r χ₁ χ₂ E δ)
    {t : ℝ} (ht : |t| ≤ T) {q : R3} (hq : ‖q‖ ≤ (r : ℝ) ^ (β / 80)) {x y : Site}
    (hx : Site.norm x ≤ Csupp * r) (hy : Site.norm y ≤ Csupp * r)
    (hGb : ∀ s ∈ Set.Icc a b, IsBoundaryBlock Φ s x y (Gb s x y) ∧ IsBoundaryBlock Φ s y x (Gb s y x))
    (hNs : ∀ s ∈ Set.Icc a b, ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM →
      ∀ f ∈ (fun _ => (1 : ℝ)) :: Lf,
        Integrable (gNar (diffusionMatrixOf (vStarReal s) ρM aM) f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x)) ∧
        ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y Bxy ∧ IsBoundaryBlock Φ s y x Byx ∧
          matOpNorm (siteBlock M (Φ (filterFn window s δ') ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
              siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
                Φ (filterFn window s δ')) x y -
            (((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s', gNar (diffusionMatrixOf (vStarReal s) ρM aM) f t
              ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x) s') • ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ' * εJ)
    (hinc : ∀ t t' : ℝ, |t| ≤ T + 1 → |t'| ≤ T + 1 → |t - t'| ≤ (r : ℝ) ^ (-(β / 4)) → ∀ q : R3,
      ‖q‖ ≤ (r : ℝ) ^ (β / 4 / 20) →
      matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x y) ≤
        (r : ℝ) ^ (-(β / 4 / 3)))
    (hfx : ∀ s ∈ Set.Icc a b, Summable (fun z => if (r : ℝ) ^ (1 + β) < Site.norm (z - x) then
        (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ∧
      ∑' z, (if (r : ℝ) ^ (1 + β) < Site.norm (z - x) then (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ≤
        δ' * (r : ℝ) ^ (-10 : ℝ))
    (hfy : ∀ s ∈ Set.Icc a b, Summable (fun z => if (r : ℝ) ^ (1 + β) < Site.norm (z - y) then
        (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ∧
      ∑' z, (if (r : ℝ) ^ (1 + β) < Site.norm (z - y) then (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ≤
        δ' * (r : ℝ) ^ (-10 : ℝ)) :
    let g : ℝ → Matrix (Fin M) (Fin M) ℂ := fun s =>
      ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
        ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))
    (∀ o o' : Fin M, Integrable fun s => g s o o') ∧
    matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
        (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
          Matrix.of fun o o' => ∫ s, g s o o') ≤ δ * (r : ℝ) ^ (-(β / 16)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨hδ'0, hrr, -, -, -⟩ : 0 < δ' ∧ (r : ℝ) ^ 2 * δ' = ((r : ℝ) ^ (β / 1200)) ^ 600 ∧ True ∧ True ∧ True := by
    subst hδ'def
    refine ⟨by positivity, ?_, trivial, trivial, trivial⟩
    rw [z_pow' 600 (e := β / 2) (by ring), ← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  obtain ⟨hδlo', hδ1, hadm'⟩ := hadm
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδlo'
  have hδδ' : δ' ≤ δ / ((r : ℝ) ^ (β / 1200)) ^ 600 := hδ'def ▸ delta_le_div hr0 hδlo'
  have hh0 : (0 : ℝ) < (r : ℝ) ^ (-10 : ℝ) := by positivity
  have hh1 : (r : ℝ) ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  obtain ⟨n, hn, hqn⟩ := exists_meshPt hh0 hh1 hq
  have hρz : ((r : ℝ) ^ (β / 1200)) ^ 2400 = (r : ℝ) ^ (2 * β) := z_pow' 2400 (by ring)
  have hcos : cosTest zeta (((r : ℝ) ^ (β / 1200)) ^ 2400) (meshPt ((r : ℝ) ^ (-10 : ℝ)) n) ∈ Lf := by
    rw [hρz, hLf]
    exact mem_testList_cos hn
  have hsin : sinTest zeta (((r : ℝ) ^ (β / 1200)) ^ 2400) (meshPt ((r : ℝ) ^ (-10 : ℝ)) n) ∈ Lf := by
    rw [hρz, hLf]
    exact mem_testList_sin hn
  have hres' : ResGood ((a₀ + a) / 2) ((b + b₀) / 2) (((r : ℝ) ^ (β / 1200)) ^ 3) Csupp M r Hm := by
    rw [z_pow' 3 (e := β / 400) (by ring)]
    exact hres
  have hrβ4 : (r : ℝ) ^ (-(β / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
  have ha' : (a₀ + a) / 2 + δ' ≤ a := by linarith
  have hb' : b + 2 * δ' ≤ (b + b₀) / 2 := by linarith
  have hfar : δ' * (r : ℝ) ^ (-10 : ℝ) ≤ δ' * (1 / ((r : ℝ) ^ (β / 1200)) ^ 200) := by
    rw [one_div_z_pow 200 (e := β / 6) (by ring)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hδ'0.le
  refine block_final hAlg hMeas hFrz hΦ hrpos hβ0 hres' hx hy (hLs χ₁ hχ₁).1 (hLs χ₁ hχ₁).2 (hLs χ₂ hχ₂).1
    (hLs χ₂ hχ₂).2 hLb hT.le (hLbd χ₁ hχ₁).2.1 (hLbd χ₂ hχ₂).2.1 (hLbd χ₁ hχ₁).2.2 (hLbd χ₂ hχ₂).2.2
    (hLbd χ₁ hχ₁).1 (hLbd χ₂ hχ₂).1 (by rw [z_pow' 25 (e := β / 48) (by ring)]; exact hr7) hδ0 hδ'0 hδδ' hadm' ha'
    hb' hab ?_ (haHc.mono (Set.Icc_subset_Icc ha.le hb.le)) (hρc.mono (Set.Icc_subset_Icc ha.le hb.le)) ?_ hh0 hh1
    (mesh_le_z hr1 hβ1) hrr ht hqn (by rw [z_pow' 15 (e := β / 80) (by ring)]; exact hq) (ux_le hr0 hx hr5)
    (rfar_le hr1 hβ0 hCs hr6) ?_ hGb ?_ (fun s hs => ⟨(hfx s hs).1, (hfx s hs).2.trans hfar⟩)
    (fun s hs => ⟨(hfy s hs).1, (hfy s hs).2.trans hfar⟩)
  · -- increments (Proposition 20.1)
    intro t' ht'
    rw [z300_div hr0 hrr] at ht'
    have ht'T : |t'| ≤ T + 1 := by
      have := abs_sub_abs_le_abs_sub t' t
      rw [abs_sub_comm t' t] at this
      linarith
    have h := hinc t t' (by linarith) ht'T ht' q (by rw [show β / 4 / 20 = β / 80 by ring]; exact hq)
    rw [one_div_z_pow 100 (e := β / 4 / 3) (by ring)]
    exact h
  · -- `DM` is the Hölder pair's matrix on `[a, b]` (uniqueness in Proposition 17.2)
    intro s hs
    obtain ⟨aM, ρM, hlim, hDMs⟩ := hDM s hs
    have hs₀ : s ∈ Set.Icc a₀ b₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨e1, e2⟩ := huM s ⟨hs₀, hs₀⟩ aM (aH s) ρM (ρH s) hlim (hlimH s hs₀)
    rw [hDMs, e1, e2]
  · intro s hs
    obtain ⟨aM, ρM, hlim, hDMs⟩ := hDM s hs
    rw [hDMs]
    exact hgood s hs aM ρM hlim
  · -- the narrow filter at `s` (Proposition 21.4)
    intro s hs f hf
    obtain ⟨aM, ρM, hlim, hDMs⟩ := hDM s hs
    have hf' : f ∈ (fun _ => (1 : ℝ)) :: Lf := by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact List.mem_cons_self
      rcases List.mem_cons.1 hf with rfl | hf
      · exact List.mem_cons_of_mem _ hcos
      rcases List.mem_cons.1 hf with rfl | hf
      · exact List.mem_cons_of_mem _ hsin
      exact absurd hf List.not_mem_nil
    obtain ⟨hint, Bxy, Byx, hBxy, hByx, hbd⟩ := hNs s hs aM ρM hlim f hf'
    rw [hDMs]
    refine ⟨hint, Bxy, Byx, hBxy, hByx, hbd.trans ?_⟩
    rw [one_div_z_pow 200 (e := β / 6) (by ring)]
    exact mul_le_mul_of_nonneg_left hεJ hδ'0.le

end QD.Blocks
