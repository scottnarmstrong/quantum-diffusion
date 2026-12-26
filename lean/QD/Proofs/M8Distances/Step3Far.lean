module

public import QD.Statements.M1.Continuation
public import QD.Lib.ContinuationCompose
public import QD.Lib.SpecGapConj
public import QD.Lib.DistOppSelf

/-!
# Lemma 13.8, Step 3: the comparison continued to far horizons

Step 3 bounds `dist_{1-s'}(cont_{s'-c}X_c, cont_{s'-t}X_t)` at every mesh horizon `s' ≥ c`. Step 3 of the paper compares only at a
horizon `s₁` inside the interval; beyond it, Proposition 5.9 (Lipschitz bounds (A) and (B) of `QD.Continuation.Stmt`, an input)
moves the comparison from `s₁` to `s' ≥ s₁` at the cost of one factor `C_cont`, since continuations compose
(`QD.Lib.ContinuationCompose.continuation_add`: `cont_{s'-c} = cont_{s'-s₁} ∘ cont_{s₁-c}`). The factor is absorbed by
`rpow_absorb_kCorr` (`Step3KCorr`). The constants `R₀, C` depend on `c_*, I` only.
Each theorem has two clauses with the same `R₀, C`: (near) from a horizon `t` to `s₁ ≥ t`, data within `R₀` of the reference
`K_t` stay within `C·dist` of `K_{s₁}` (given that `K` continues to itself, `continuation_walkKernel`), and the continuation is
defined; (far) the comparison at `s₁` passes to `s' ≥ s₁`.
* `far_opp`: conjugate pair (`distOpp`, data within `R₀` of the reference, Ward pairs);
* `far_same`: repeated pair (`distSame`, `C((1 - s') + η)/((1 - s₁) + η) ≤ C`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.M8Distances

open QD.Lib.ContinuationCompose

/-- `cont_{s'-s₁}(cont_{s₁-c}X) = cont_{s'-c}X`. -/
lemma continuation_comp {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {c s₁ s' : ℝ}
    {X : Matrix n n ℂ} (h : IsUnit (1 - ((s₁ - c : ℝ) : ℂ) • (X * cplx S))) :
    continuation S (s' - s₁) (continuation S (s₁ - c) X) = continuation S (s' - c) X := by
  rw [← continuation_add h]
  ring_nf

/-- `‖Δ‖ = η > 0` for the conjugate pair `(E + iη, E - iη)`. -/
lemma norm_specGap_pos {E η : ℝ} (hη : 0 < η) : 0 < ‖specGap (⟨E, η⟩ : ℂ) ⟨E, -η⟩‖ := by
  have e : (⟨E, -η⟩ : ℂ) = conj ⟨E, η⟩ := Complex.ext (by simp) (by simp)
  rw [e, QD.Lib.SpecGapConj.specGap_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  exact hη

/-- **The conjugate pair at a far horizon.** From Proposition 5.9 (A): if at the horizon `s₁` both continued data are Ward pairs
within `R₀` of the reference, the distance at `s' ≥ s₁` is at most `C` times the distance at `s₁`. -/
theorem far_opp (hCont : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 →
      (∀ t s₁ : ℝ, 0 ≤ t → t ≤ s₁ → s₁ ≤ 1 → ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
        let S := walkMatrix c Λ
        let z₁ : ℂ := ⟨E, η⟩
        let z₂ : ℂ := ⟨E, -η⟩
        let Δ := specGap z₁ z₂
        let vs := vStarPair (scStieltjes z₁) (scStieltjes z₂)
        let K := fun s : ℝ => walkKernel S s (scStieltjes z₁) (scStieltjes z₂)
        WardPair S (1 - t) Δ v X → WardPair S (1 - t) Δ (fun _ => vs) (K t) →
        continuation S (s₁ - t) (K t) = K s₁ →
        distOpp S (cellAverage 𝒢) (1 - t) Δ vs v X (fun _ => vs) (K t) ≤ ENNReal.ofReal R₀ →
        IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X * cplx S)) ∧
          distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v (continuation S (s₁ - t) X) (fun _ => vs) (K s₁) ≤
            ENNReal.ofReal C * distOpp S (cellAverage 𝒢) (1 - t) Δ vs v X (fun _ => vs) (K t)) ∧
      ∀ c₀ t s₁ s' : ℝ, 0 ≤ s₁ → s₁ ≤ s' → s' ≤ 1 →
      ∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ),
        let S := walkMatrix c Λ
        let z₁ : ℂ := ⟨E, η⟩
        let z₂ : ℂ := ⟨E, -η⟩
        let Δ := specGap z₁ z₂
        let vs := vStarPair (scStieltjes z₁) (scStieltjes z₂)
        let Y := continuation S (s₁ - c₀) X
        let Y' := continuation S (s₁ - t) X'
        IsUnit (1 - ((s₁ - c₀ : ℝ) : ℂ) • (X * cplx S)) → IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X' * cplx S)) →
        WardPair S (1 - s₁) Δ v Y → WardPair S (1 - s₁) Δ v' Y' →
        distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v Y (fun _ => vs)
            (walkKernel S s₁ (scStieltjes z₁) (scStieltjes z₂)) ≤ ENNReal.ofReal R₀ →
        distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v' Y' (fun _ => vs)
            (walkKernel S s₁ (scStieltjes z₁) (scStieltjes z₂)) ≤ ENNReal.ofReal R₀ →
        distOpp S (cellAverage 𝒢) (1 - s') Δ vs v (continuation S (s' - c₀) X) v' (continuation S (s' - t) X') ≤
          ENNReal.ofReal C * distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v Y v' Y' := by
  obtain ⟨R₀, C, hR₀, hC, h⟩ := hCont.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₀, C, hR₀, hC, fun Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 => ⟨?_, ?_⟩⟩
  all_goals have hΔ0 : 0 < ‖specGap (⟨E, η⟩ : ℂ) ⟨E, -η⟩‖ := norm_specGap_pos hη
  · intro t s₁ ht hts hs1 v X S z₁ z₂ Δ vs K hW hWK hK hd
    have hL := ((h Λ hΛ c hc hdeg 𝒢).1 E E η hE hE hη.le hη1).1 t s₁ ht hts hs1
      (add_pos_of_pos_of_nonneg hΔ0 (by linarith))
    simp only [hη, ↓reduceIte] at hL
    refine ⟨hL.1 v X hW hd, ?_⟩
    have hself : distOpp S (cellAverage 𝒢) (1 - t) Δ vs (fun _ => vs) (K t) (fun _ => vs) (K t) ≤ ENNReal.ofReal R₀ := by
      rw [QD.Lib.distOpp_self]
      exact bot_le
    have := hL.2 v (fun _ => vs) X (K t) hW hWK hd hself
    rwa [hK] at this
  intro c₀ t s₁ s' hs0 hs hs' v v' X X' S z₁ z₂ Δ vs Y Y' hu hu' hW hW' hd hd'
  have hL := ((h Λ hΛ c hc hdeg 𝒢).1 E E η hE hE hη.le hη1).1 s₁ s' hs0 hs hs'
    (add_pos_of_pos_of_nonneg hΔ0 (by linarith))
  simp only [hη, ↓reduceIte] at hL
  have := hL.2 v v' Y Y' hW hW' hd hd'
  rwa [continuation_comp hu, continuation_comp hu'] at this

/-- **The repeated pair at a far horizon.** From Proposition 5.9 (B): if at the horizon `s₁` both continued data are within `R₀`
of the reference, the distance at `s' ≥ s₁` is at most `C` times the distance at `s₁`. -/
theorem far_same (hCont : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 →
      (∀ t s₁ : ℝ, 0 ≤ t → t ≤ s₁ → s₁ ≤ 1 → ∀ X : Matrix Λ Λ ℂ,
        let S := walkMatrix c Λ
        let z : ℂ := ⟨E, η⟩
        let K := fun s : ℝ => walkKernel S s (scStieltjes z) (scStieltjes z)
        continuation S (s₁ - t) (K t) = K s₁ → distSame (1 - t) η X (K t) ≤ R₀ →
        IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X * cplx S)) ∧
          distSame (1 - s₁) η (continuation S (s₁ - t) X) (K s₁) ≤ C * distSame (1 - t) η X (K t)) ∧
      ∀ c₀ t s₁ s' : ℝ, 0 ≤ s₁ → s₁ ≤ s' → s' ≤ 1 →
      ∀ X X' : Matrix Λ Λ ℂ,
        let S := walkMatrix c Λ
        let z : ℂ := ⟨E, η⟩
        let Y := continuation S (s₁ - c₀) X
        let Y' := continuation S (s₁ - t) X'
        IsUnit (1 - ((s₁ - c₀ : ℝ) : ℂ) • (X * cplx S)) → IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X' * cplx S)) →
        distSame (1 - s₁) η Y (walkKernel S s₁ (scStieltjes z) (scStieltjes z)) ≤ R₀ →
        distSame (1 - s₁) η Y' (walkKernel S s₁ (scStieltjes z) (scStieltjes z)) ≤ R₀ →
        distSame (1 - s') η (continuation S (s' - c₀) X) (continuation S (s' - t) X') ≤ C * distSame (1 - s₁) η Y Y' := by
  obtain ⟨R₀, C, hR₀, hC, h⟩ := hCont.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₀, C, hR₀, hC, fun Λ hΛ c hc hdeg E η hE hη hη1 => ⟨?_, ?_⟩⟩
  · intro t s₁ ht hts hs1 X S z K hK hd
    have hL := ((h Λ hΛ c hc hdeg ⊥).2 E E η hE hE hη.le hη1 true).1 t s₁ ht hts hs1 (by linarith)
    simp only [hη, ↓reduceIte] at hL
    refine ⟨hL.1 X hd, ?_⟩
    have hself : distSame (1 - t) η (K t) (K t) ≤ R₀ := by simp [distSame, matOpNorm, hR₀.le]
    have h1 := hL.2 X (K t) hd hself
    rw [hK] at h1
    have hd0 : 0 ≤ distSame (1 - t) η X (K t) := mul_nonneg (by linarith) (by unfold matOpNorm; positivity)
    have hfrac : ((1 - s₁) + η) / ((1 - t) + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    calc _ ≤ C * (((1 - s₁) + η) / ((1 - t) + η)) * distSame (1 - t) η X (K t) := h1
      _ ≤ C * 1 * distSame (1 - t) η X (K t) := by gcongr
      _ = C * distSame (1 - t) η X (K t) := by ring
  intro c₀ t s₁ s' hs0 hs hs' X X' S z Y Y' hu hu' hd hd'
  have hL := ((h Λ hΛ c hc hdeg ⊥).2 E E η hE hE hη.le hη1 true).1 s₁ s' hs0 hs hs' (by linarith)
  simp only [hη, ↓reduceIte] at hL
  have h1 := hL.2 Y Y' hd hd'
  rw [continuation_comp hu, continuation_comp hu'] at h1
  have hd0 : 0 ≤ distSame (1 - s₁) η Y Y' := mul_nonneg (by linarith) (by unfold matOpNorm; positivity)
  have hfrac : ((1 - s') + η) / ((1 - s₁) + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  calc _ ≤ C * (((1 - s') + η) / ((1 - s₁) + η)) * distSame (1 - s₁) η Y Y' := h1
    _ ≤ C * 1 * distSame (1 - s₁) η Y Y' := by gcongr
    _ = C * distSame (1 - s₁) η Y Y' := by ring

end QD.M8Distances
