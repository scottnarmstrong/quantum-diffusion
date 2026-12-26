module

public import QD.Proofs.M8Distances.ChainDist
public import QD.Proofs.M8Distances.DistMesh

/-!
# Lemma 13.8, the strict-bounds step: the chain tools at one walk and one parameter (proof of Lemma 13.8)

The chain lemmas `distOpp_interleave_le`, `distSame_interleave_le` and the last links `distOpp_last_link`, `distSame_last_link`
have constants chosen after `c_*, I` and conclusions for every box, walk, grid and parameter. For the assembly at one sample they are
needed at one walk `c`, box `Λ`, grid `𝒢` and parameter `z`: `OppChainAt`, `SameChainAt`, `OppLastAt`, `SameLastAt` (with the
distances `dW` (datum from the walk), `dO` (two data) and `sW` (repeated pair from the walk)), and `*_at` instantiate them.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The distance of a conjugate-pair datum `(v, X)` from the walk at time `s`. -/
noncomputable def dW (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (s : ℝ) (v : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
    v X (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
    (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes (conj z)))

/-- The distance between two conjugate-pair data at horizon `1 - s`. -/
noncomputable def dO (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (s : ℝ) (v : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
    v X v' X'

/-- The distance of a repeated-pair datum from the walk at time `s`. -/
noncomputable def sW (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (z : ℂ) (s : ℝ) (X : Matrix Λ Λ ℂ) : ℝ :=
  distSame (1 - s) z.im X (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z))

/-- The conjugate-pair chain at one walk and parameter. -/
def OppChainAt (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (R C : ℝ) : Prop :=
  ∀ (n : ℕ) (cs : ℕ → ℝ) (t : ℝ) (vm vp : ℕ → Λ → ℂ) (vt : Λ → ℂ) (Xm Xp : ℕ → Matrix Λ Λ ℂ) (Xt : Matrix Λ Λ ℂ)
    (μ ρ εJ εI : ℝ), 1 ≤ n → 0 ≤ cs 0 → (∀ i, i + 1 < n → cs i ≤ cs (i + 1)) → cs (n - 1) ≤ t → t ≤ 1 →
    (∀ i < n, WardPair (walkMatrix c Λ) (1 - cs i) (specGap z (conj z)) (vm i) (Xm i) ∧
      WardPair (walkMatrix c Λ) (1 - cs i) (specGap z (conj z)) (vp i) (Xp i)) →
    WardPair (walkMatrix c Λ) (1 - t) (specGap z (conj z)) vt Xt →
    μ ≤ R → 0 ≤ ρ → ρ ≤ R → C * ρ ≤ R → 0 ≤ εJ → 0 ≤ εI →
    dW c Λ 𝒢 z (cs 0) (vm 0) (Xm 0) ≤ ENNReal.ofReal μ →
    (∀ i < n, dW c Λ 𝒢 z (cs i) (vm i) (Xm i) ≤ ENNReal.ofReal ρ ∧ dW c Λ 𝒢 z (cs i) (vp i) (Xp i) ≤ ENNReal.ofReal ρ) →
    dW c Λ 𝒢 z t vt Xt ≤ ENNReal.ofReal ρ →
    (∀ i < n, dO c Λ 𝒢 z (cs i) (vm i) (Xm i) (vp i) (Xp i) ≤ ENNReal.ofReal εJ) →
    (∀ i, i + 1 < n → dO c Λ 𝒢 z (cs (i + 1)) (vp i) (continuation (walkMatrix c Λ) (cs (i + 1) - cs i) (Xp i))
      (vm (i + 1)) (Xm (i + 1)) ≤ ENNReal.ofReal εI) →
    dO c Λ 𝒢 z t (vp (n - 1)) (continuation (walkMatrix c Λ) (t - cs (n - 1)) (Xp (n - 1))) vt Xt ≤ ENNReal.ofReal εI →
    dW c Λ 𝒢 z t vt Xt ≤ ENNReal.ofReal C * ENNReal.ofReal μ + ENNReal.ofReal C * ENNReal.ofReal (n * (εJ + εI))

/-- The repeated-pair chain at one walk and parameter. -/
def SameChainAt (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (z : ℂ) (R C : ℝ) : Prop :=
  ∀ (n : ℕ) (cs : ℕ → ℝ) (t : ℝ) (Xm Xp : ℕ → Matrix Λ Λ ℂ) (Xt : Matrix Λ Λ ℂ) (μ ρ εJ εI : ℝ),
    1 ≤ n → 0 ≤ cs 0 → (∀ i, i + 1 < n → cs i ≤ cs (i + 1)) → cs (n - 1) ≤ t → t ≤ 1 →
    μ ≤ R → 0 ≤ ρ → ρ ≤ R → C * ρ ≤ R →
    sW c Λ z (cs 0) (Xm 0) ≤ μ → (∀ i < n, sW c Λ z (cs i) (Xm i) ≤ ρ ∧ sW c Λ z (cs i) (Xp i) ≤ ρ) →
    sW c Λ z t Xt ≤ ρ →
    (∀ i < n, distSame (1 - cs i) z.im (Xm i) (Xp i) ≤ εJ) →
    (∀ i, i + 1 < n → distSame (1 - cs (i + 1)) z.im
      (continuation (walkMatrix c Λ) (cs (i + 1) - cs i) (Xp i)) (Xm (i + 1)) ≤ εI) →
    distSame (1 - t) z.im (continuation (walkMatrix c Λ) (t - cs (n - 1)) (Xp (n - 1))) Xt ≤ εI →
    sW c Λ z t Xt ≤ C * μ + C * (n * (εJ + εI))

/-- The conjugate-pair last link at one walk and parameter. -/
def OppLastAt (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (R C : ℝ) : Prop :=
  ∀ (c₀ t s' ρ ε δ : ℝ) (vc vt : Λ → ℂ) (Xc Xt : Matrix Λ Λ ℂ), 0 ≤ c₀ → c₀ ≤ t → t ≤ s' → s' ≤ 1 →
    s' - t ≤ δ → 0 ≤ ρ → ρ ≤ R → 0 ≤ ε → ε ≤ 1 →
    WardPair (walkMatrix c Λ) (1 - c₀) (specGap z (conj z)) vc Xc →
    WardPair (walkMatrix c Λ) (1 - t) (specGap z (conj z)) vt Xt →
    dW c Λ 𝒢 z c₀ vc Xc ≤ ENNReal.ofReal ρ → dW c Λ 𝒢 z t vt Xt ≤ ENNReal.ofReal ρ →
    dO c Λ 𝒢 z s' vc (continuation (walkMatrix c Λ) (s' - c₀) Xc) vt (continuation (walkMatrix c Λ) (s' - t) Xt) ≤
      ENNReal.ofReal ε →
    dO c Λ 𝒢 z t vc (continuation (walkMatrix c Λ) (t - c₀) Xc) vt Xt ≤ ENNReal.ofReal (ε + C * δ * z.im⁻¹ ^ 6)

/-- The repeated-pair last link at one walk and parameter. -/
def SameLastAt (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (z : ℂ) (R C : ℝ) : Prop :=
  ∀ (c₀ t s' ρ ε δ : ℝ) (Xc Xt : Matrix Λ Λ ℂ), 0 ≤ c₀ → c₀ ≤ t → t ≤ s' → s' ≤ 1 →
    s' - t ≤ δ → 0 ≤ ρ → ρ ≤ R → 0 ≤ ε → ε ≤ 1 → sW c Λ z c₀ Xc ≤ ρ → sW c Λ z t Xt ≤ ρ →
    distSame (1 - s') z.im (continuation (walkMatrix c Λ) (s' - c₀) Xc) (continuation (walkMatrix c Λ) (s' - t) Xt) ≤ ε →
    distSame (1 - t) z.im (continuation (walkMatrix c Λ) (t - c₀) Xc) Xt ≤ ε + C * δ * z.im⁻¹ ^ 6

/-- The four tools with their constants, for every box, walk, grid and parameter. -/
theorem dist_tools (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₁ C₁ R₂ C₂ R₃ C₃ R₄ C₄ : ℝ, 0 < R₁ ∧ 0 < C₁ ∧ 0 < R₂ ∧ 0 < C₂ ∧ 0 < R₃ ∧ 0 < C₃ ∧ 0 < R₄ ∧ 0 < C₄ ∧
    ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
      OppChainAt c Λ 𝒢 z R₁ C₁ ∧ SameChainAt c Λ z R₂ C₂ ∧ OppLastAt c Λ 𝒢 z R₃ C₃ ∧ SameLastAt c Λ z R₄ C₄ := by
  obtain ⟨R₁, C₁, h1, h1', k1⟩ := distOpp_interleave_le hC hK hc0 hc1 ha hab hb
  obtain ⟨R₂, C₂, h2, h2', k2⟩ := distSame_interleave_le hC hK hc0 hc1 ha hab hb
  obtain ⟨R₃, C₃, h3, h3', k3⟩ := distOpp_last_link hC hc0 hc1 ha hab hb
  obtain ⟨R₄, C₄, h4, h4', k4⟩ := distSame_last_link hC hc0 hc1 ha hab hb
  exact ⟨R₁, C₁, R₂, C₂, R₃, C₃, R₄, C₄, h1, h1', h2, h2', h3, h3', h4, h4', fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 =>
    ⟨k1 Λ hΛ c hc hdeg 𝒢 z hz hη hη1, k2 Λ hΛ c hc hdeg z hz hη hη1, k3 Λ hΛ c hc hdeg 𝒢 z hz hη hη1,
      k4 Λ hΛ c hc hdeg z hz hη hη1⟩⟩

end QD.M8Distances
