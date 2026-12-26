module

public import QD.Proofs.FContinuation.BErrUnionShape
public import QD.Proofs.FContinuation.BErrUnionWard
public import QD.Proofs.FContinuation.BErrUnionNum
public import QD.Proofs.FContinuation.BStep2Gap
public import QD.Proofs.FContinuation.Setting
public import QD.Proofs.FContinuation.Input

/-!
# Proposition 11.5, part (b): the error bounds at one path from the estimates at the next mesh point

proof of Proposition 11.5. At one path, outside the failure events: the facts of the event at `s₁` and `s₂`
(`PtFacts`: the input is Hermitian, the branch, the blocks of `G` at most `R_v`, the small distances; `ptFacts_of` reads them
from `EventHyp`), the blocks of `G(s₂) - G(s₁)` at most `dv` (clause (a)), the estimates at the next mesh point `s'` with error
`e/4` (`meshEst`), `s' - s₂` small for the constant `K = C₁(n² + R_v + 1)` and `ρ ≤ e/4`, `C₀² dv ≤ e/4`: then `bErr` with the
error `e` (`bErr_at`, from `bErr_of_step2`, `cube_gap`, `hq_of_blocks`, `wardPair_real` and `err_sum_le`).
-/

@[expose] public section

open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.CubeBox

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The facts of the event at one time `t` for the pair `(z₁, z₂)`: the input `H` is Hermitian, `g₁`, `g₂` are on the branch,
the blocks of the resolvents are at most `R_v`, and the two distances are at most `ε₂`. -/
def PtFacts (c : Cond) (𝒢 : Finpartition Λ) (η ε₂ Rv : ℝ) (z₁ z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ≥0)
    (g₁ g₂ : Λ → ℂ) : Prop :=
  H.IsHermitian ∧ M4.IsStabilityBranch H (walkMatrix c Λ) t z₁ g₁ ∧ M4.IsStabilityBranch H (walkMatrix c Λ) t z₂ g₂ ∧
  (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁) x y) ≤ Rv) ∧
  (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂) x y) ≤ Rv) ∧
  distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z₁ (conj z₂) (mscF z₁) (mscLowF z₂) g₁ (fun x => conj (g₂ x))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂)ᴴ) ≤
    ENNReal.ofReal ε₂ ∧
  distSame (1 - (t : ℝ)) η (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂))
    (walkKernel (walkMatrix c Λ) t (mscF z₁) (mscF z₂)) ≤ ε₂

/-- The facts of the event at a time up to `σ`, from the hypothesis of the statement. -/
lemma ptFacts_of {Ω : Type} {c : Cond} {n : ℕ} {J ν₀ ε₂ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {sJ sF : ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    {gP : ℂ → ℝ≥0 → Ω → Λ → ℂ} {B : Set Ω} (hB : EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B) {ω : Ω}
    (hω : ω ∈ B) {t : ℝ≥0} (h1 : sJ ≤ t) (h2 : t ≤ σ ω) (hH : (H' t ω).IsHermitian) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U)
    (hz₂ : z₂ ∈ U) :
    PtFacts c 𝒢 η ε₂ ((J ^ ν₀) ^ 2) z₁ z₂ (H' t ω) t (gP z₁ t ω) (gP z₂ t ω) := by
  have a := hB ω hω t h1 h2 z₁ hz₁
  have b := hB ω hω t h1 h2 z₂ hz₂
  exact ⟨hH, a.1, b.1, a.2.2.2.1.1, b.2.2.2.1.1, (a.2.2.2.2.2.1 z₂ hz₂).1, (a.2.2.2.2.2.1 z₂ hz₂).2⟩

/-- On the branch the trace field solves (5.1). -/
lemma solves_of_branch' {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hb : M4.IsStabilityBranch H S t z g) : SolvesShifted H S t z g := by
  rcases hb with h | h
  · exact h.2.1
  · exact solves_of_branch (Or.inr h) h.1

/-- The trace field `v` of the pair is at most `R_v` when the diagonal blocks are. -/
lemma norm_traceGap_le (hM : 0 < M) {S : Matrix Λ Λ ℝ} {t : ℝ} {z₁ z₂ : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₁ g₂ : Λ → ℂ} {Rv : ℝ} (hb₁ : M4.IsStabilityBranch H S t z₁ g₁) (hb₂ : M4.IsStabilityBranch H S t z₂ g₂)
    (h₁ : ∀ x y, matOpNorm (block (shiftedResolvent H S t z₁ g₁) x y) ≤ Rv)
    (h₂ : ∀ x y, matOpNorm (block (shiftedResolvent H S t z₂ g₂) x y) ≤ Rv) (x : Λ) :
    ‖traceGap g₁ (fun y => conj (g₂ y)) x‖ ≤ Rv := by
  have n₁ : ‖g₁ x‖ ≤ Rv := by
    rw [(solves_of_branch' hb₁).2 x]
    exact (norm_siteTrace_le hM _ x).trans (h₁ x x)
  have n₂ : ‖g₂ x‖ ≤ Rv := by
    rw [(solves_of_branch' hb₂).2 x]
    exact (norm_siteTrace_le hM _ x).trans (h₂ x x)
  refine (norm_div_two_I_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

/-- The constant `K = (C₀ + C_g)(n² + R_v + 1)` dominates `K_g = C_g n²`, `C₀n²` and `C₀(R_v + 1)`. -/
lemma mesh_K_facts {n : ℕ} (hn : 1 ≤ n) {C₀ Cg Rv : ℝ} (hC₀ : 1 ≤ C₀) (hCg : 0 < Cg) (hRv : 0 ≤ Rv) :
    0 < Cg * (n : ℝ) ^ 2 ∧ Cg * (n : ℝ) ^ 2 ≤ (C₀ + Cg) * ((n : ℝ) ^ 2 + Rv + 1) ∧
    C₀ * (n : ℝ) ^ 2 ≤ (C₀ + Cg) * ((n : ℝ) ^ 2 + Rv + 1) ∧ C₀ * (Rv + 1) ≤ (C₀ + Cg) * ((n : ℝ) ^ 2 + Rv + 1) := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
  have e : (C₀ + Cg) * ((n : ℝ) ^ 2 + Rv + 1) = C₀ * (n : ℝ) ^ 2 + C₀ * (Rv + 1) + Cg * (n : ℝ) ^ 2 + Cg * (Rv + 1) := by
    ring
  have h1 : 0 ≤ C₀ * (n : ℝ) ^ 2 := mul_nonneg (by linarith) hn2.le
  have h2 : 0 ≤ C₀ * (Rv + 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ Cg * (n : ℝ) ^ 2 := mul_nonneg hCg.le hn2.le
  have h4 : 0 ≤ Cg * (Rv + 1) := mul_nonneg hCg.le (by linarith)
  exact ⟨mul_pos hCg hn2, by linarith, by linarith, by linarith⟩

/-- **The error bounds at one path** from the estimates at the next mesh point. -/
theorem bErr_at (hinv : QD.M7aInversesClaim.Stmt) (hboxes : QD.M2Boxes.Stmt) (hward : QD.WardPairClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C₀ C₁ ε₂₀ : ℝ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → η ≤ 1 → (0 < η → (n : ℝ) ^ (-2 : ℝ) ≤ η) → (η = 0 → z₁ = z₂) →
      z₁.im = η → z₂.im = η → z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    ∀ (M : ℕ), 0 < M → ∀ (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℂ → ℝ≥0 → Λ → ℂ) (sa s₁ s₂ s' : ℝ≥0)
      (Rv dv ρ e : ℝ),
    sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s' → (s' : ℝ) ≤ 1 → (n : ℝ) ^ (-2 : ℝ) ≤ 1 - (s' : ℝ) + η →
    heightLength (1 - (s' : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η →
    PtFacts c 𝒢 η ε₂ Rv z₁ z₂ (H s₁) s₁ (g z₁ s₁) (g z₂ s₁) →
    PtFacts c 𝒢 η ε₂ Rv z₁ z₂ (H s₂) s₂ (g z₁ s₂) (g z₂ s₂) → 0 ≤ Rv →
    (∀ x, matOpNorm (block (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₁ (g z₁ s₂) -
      shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₁ (g z₁ s₁)) x x) ≤ dv) →
    (∀ x, matOpNorm (block (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₂ (g z₂ s₂) -
      shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₂ (g z₂ s₁)) x x) ≤ dv) →
    0 ≤ dv → C₀ ^ 2 * dv ≤ e / 4 → 0 ≤ e →
    3000 * ((s' : ℝ) - s₂) * (C₁ * ((n : ℝ) ^ 2 + Rv + 1)) ^ 13 ≤ ρ → ρ ≤ 1 → ρ ≤ e / 4 →
    meshEst (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂ (fun z t => shiftedResolvent (H t) (walkMatrix c Λ) t z (g z t))
      g s₁ s₂ s' (e / 4) →
    bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂ (fun z t => shiftedResolvent (H t) (walkMatrix c Λ) t z (g z t))
      g s₁ s₂ e := by
  obtain ⟨C₀, ε₂₀, hC₀, hε₂₀, hS⟩ := bErr_of_step2 hinv hc0 hc1 ha hab hb
  obtain ⟨Cg, hCg, hgap⟩ := cube_gap hboxes hc0 hc1
  refine ⟨C₀, C₀ + Cg, ε₂₀, hC₀, by linarith, hε₂₀, ?_⟩
  intro ε₂ hε0 hε n Λ hΛ hn c hc hdeg 𝒢 η z₁ z₂ hη0 hη1 hηn hz h₁ h₂ hr₁ hr₂ M hM H g sa s₁ s₂ s' Rv dv ρ e g1 g2 g3 hs'1
    hlow hh P₁ P₂ hRv hd₁ hd₂ hdv hC₀dv he hρ hρ1 hρe hmesh
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn0
  have hbox := isBox_of_isCubeOfSide hΛ hn
  obtain ⟨hH₁, hb₁₁, hb₂₁, hR₁₁, hR₂₁, hdo₁, hds₁⟩ := P₁
  obtain ⟨hH₂, hb₁₂, hb₂₂, hR₁₂, hR₂₂, hdo₂, hds₂⟩ := P₂
  have hlow₂ : mscLowF z₂ = conj (mscF z₂) := by
    have e' : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl h₂.symm
    have := mscLowF_eq (E := z₂.re) hη0
    rwa [e'] at this
  have ho₁ := small_of_distFromWalk hε0.le h₁ h₂ hdo₁
  have ho₂ := small_of_distFromWalk hε0.le h₁ h₂ hdo₂
  rw [hlow₂] at ho₁ ho₂
  have hs₁1 : (s₁ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 (g2.trans g3)).trans hs'1
  have hs₂1 : (s₂ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 g3).trans hs'1
  have hward' : η = 0 → WardPair (walkMatrix c Λ) (1 - (s₁ : ℝ)) 0 (traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x))
        (twoRes (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₁ (g z₁ s₁))
          (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₂ (g z₂ s₁))ᴴ) ∧
      WardPair (walkMatrix c Λ) (1 - (s₂ : ℝ)) 0 (traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x))
        (twoRes (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₁ (g z₁ s₂))
          (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₂ (g z₂ s₂))ᴴ) := by
    intro h0
    obtain rfl := hz h0
    have him : z₁.im = 0 := h₁.trans h0
    exact ⟨wardPair_real hward hc0 hc1 hbox hc hdeg hM hH₁ s₁.coe_nonneg hs₁1 him (solves_of_branch' hb₁₁),
      wardPair_real hward hc0 hc1 hbox hc hdeg hM hH₂ s₂.coe_nonneg hs₂1 him (solves_of_branch' hb₁₂)⟩
  have hq := hq_of_blocks hM 𝒢 (solves_of_branch' hb₁₁).2 (solves_of_branch' hb₂₁).2 (solves_of_branch' hb₁₂).2
    (solves_of_branch' hb₂₂).2 hd₁ hd₂
  obtain ⟨hKg, hKgK, hC₀K, hC₀R⟩ := mesh_K_facts hn hC₀ hCg hRv
  have hgap' := hgap n Λ hΛ hn c hc hdeg
  have hmain := hS ε₂ hε0 hε n Λ hΛ hn c hc hdeg 𝒢 η z₁ z₂ hη0 hη1 hηn hz h₁ h₂ hr₁ hr₂ M
    (fun z t => shiftedResolvent (H t) (walkMatrix c Λ) t z (g z t)) g sa s₁ s₂ s'
    (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (mscF z₁) (mscLowF z₂))
    (twoRes (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₁ (g z₁ s₁)) (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₂ (g z₂ s₁))ᴴ)
    (twoRes (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₁ (g z₁ s₂)) (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₂ (g z₂ s₂))ᴴ)
    (twoRes (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₁ (g z₁ s₁)) (shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z₂ (g z₂ s₁)))
    (twoRes (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₁ (g z₁ s₂)) (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z₂ (g z₂ s₂)))
    (traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x)) (traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x))
    ((C₀ + Cg) * ((n : ℝ) ^ 2 + Rv + 1)) (Cg * (n : ℝ) ^ 2) Rv ρ (e / 4) dv rfl rfl rfl rfl rfl rfl rfl rfl g1 g2 g3
    hs'1 hlow hh ho₁ ho₂ hds₁ hds₂ hRv (norm_traceGap_le hM hb₁₁ hb₂₁ hR₁₁ hR₂₁)
    (norm_traceGap_le hM hb₁₂ hb₂₂ hR₁₂ hR₂₂) hKg hKgK hC₀K hC₀R hgap' (by positivity) hdv hρ hρ1 hq hward'
    hmesh.1 hmesh.2.1 hmesh.2.2
  exact bErr_mono hmain (err_sum_le he hρe hρ1 hC₀dv)

end QD.FContinuation
