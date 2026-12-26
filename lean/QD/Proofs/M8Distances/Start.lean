module

public import QD.Defs.M8.Stopping
public import QD.Lib.M8Path
public import QD.Lib.UpperUniqueHermitian

/-!
# Lemma 13.8, Step 0: the bounds of the lemma, and the left side of `s₀`

`QD.M8Distances.Good` is the conjunction of the four bounds of the lemma at one time-side, for the input `H`
there, the parameter `z_j`, an upper solution `g`, the initial resolvent `G₀ = G_{s₀}(z_j)` and the distance bound `K`
(`K = C_dist μ₀ + Cℓ_in^{-0.014}` in the lemma).

At the left side of `s₀` the comparison path is `Ĥ_{s₀}` (`QD.Lib.M8Path.comparisonPathLeft_startTime`), the upper solution is
the initial one (`QD.Lib.UpperUniqueHermitian.upperSolution_unique`), so no block has changed, and Definition 13.1 gives the
distances `≤ μ₀ ≤ K` and the displacement errors `≤ 1/4`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The four bounds of Lemma 13.8 at one time-side `t` with input `H`, at `z_j`, for the upper solution `g`: every block
changed from `G₀` by at most `ℓ_in^{-0.02}`, both distances at most `K`, and while `h̃ ≤ 2h` the three normalized pure
displacement errors at most `1/2`. -/
def Good (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (G₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (j : ℕ)
    (g : Λ → ℂ) : Prop :=
  let z := M8.param E ℓ j
  let G := shiftedResolvent H S t z g
  (∀ x y : Λ, matOpNorm (block (G - G₀) x y) ≤ ℓin ^ (-0.02 : ℝ)) ∧
    distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) ≤
      ENNReal.ofReal K ∧
    distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) ≤ K ∧
    (heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
      ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
        (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 2)

/-- At `s₀`, for the initial input `H₀` (Hermitian, with the initial estimate), every upper solution `g` at `z_j` satisfies the
bounds of the lemma against the initial resolvent of any upper solution `g₀`, once `μ₀ ≤ K`. -/
lemma good_start (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ ℓin K : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H₀.IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin)
    (hs1 : M8.startTime ℓin ≤ 1) (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀)
    (hK : μ₀ ≤ K) (hℓ : 0 ≤ ℓin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {g g₀ : Λ → ℂ}
    (hg : IsUpperSolution H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g)
    (hg₀ : IsUpperSolution H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀) :
    Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
      (shiftedResolvent H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀) H₀ (M8.startTime ℓin) j g := by
  obtain ⟨g', hg', hcl⟩ := hinit.2 j hj
  have e₁ : g = g' := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg hs0 hs1 hg hg'
  have e₀ : g₀ = g' := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg hs0 hs1 hg₀ hg'
  subst e₁ e₀
  obtain ⟨-, hd1, hd2, -, hdisp⟩ := hcl
  refine ⟨fun x y => ?_, hd1.trans (ENNReal.ofReal_le_ofReal hK), hd2.trans hK, fun _ i => (hdisp i).trans (by norm_num)⟩
  rw [sub_self]
  have e : block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := by
    funext a b
    simp [block]
  rw [e]
  simp only [matOpNorm, map_zero, norm_zero]
  exact Real.rpow_nonneg hℓ _

/-- The left side of `s₀`: the comparison path there is `Ĥ_{s₀}`, so the bounds hold. -/
lemma good_startLeft (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ ℓin K : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hH : (Hhat (M8.startTime ℓin)).IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin) (hs1 : M8.startTime ℓin ≤ 1)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat (M8.startTime ℓin)))
    (hK : μ₀ ≤ K) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {g g₀ : Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) g)
    (hg₀ : IsUpperSolution (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀) :
    Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
      (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g₀)
      (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (M8.startTime ℓin) j g := by
  rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL hLℓ] at hg ⊢
  exact good_start hM hc hdeg hH hs0 hs1 hinit hK (by linarith) hj hg hg₀

end QD.M8Distances
