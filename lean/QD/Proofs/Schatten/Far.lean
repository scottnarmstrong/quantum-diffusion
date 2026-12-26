module

public import QD.Proofs.Schatten.Forcing

/-!
# The far end of the continuation boxes (Step 2)

For a continuation box `Λ'` of side `min(n, ⌈h₀⁴⌉)` and its enlargement `𝒜` by the covering boxes, the part of the noise from
`Λ'` to `Λ ∖ 𝒜` (or back) is small by (8.23), the range of the noise directions and the size of the cube
(proof of Lemma 8.18).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The far part of the noise of a continuation box is at most `1/4` in both concatenations. -/
lemma far_cont {qr : ℝ} (hq : 1 ≤ qr) {a lo hi : Fin 3 → ℤ} {n : ℕ} (hΛ : Λ = cube a n) {h₀ : ℝ}
    (hsub : box lo hi ⊆ Λ) (hside : ∀ i, boxSide lo hi i = ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ))
    {Wf : Λ → ℝ} {R : ℝ} (hW0 : ∀ x, 0 ≤ Wf x) (hW : ∀ x, Wf x ≤ R) {γ : ℕ → ℝ} (hγ : ∀ n, 1 ≤ γ n)
    (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool) {h cC : ℝ}
    (hcomb : ∀ x y : Λ, ‖block G x y‖ ≤ 3 * R * h ^ 2 * Real.exp (-(cC * supDist x.1 y.1 / (R ^ 3 * h ^ 2))))
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hVr : ∀ i x y, block (V i) x y ≠ 0 → ∀ j : Fin 3 → ℕ, 0 < multiIndexAbs j →
      |(displacementMonomial j (x.1 - y.1) : ℝ)| ≤ 1)
    {Cb : ℝ} (hVn : ∀ i, ‖V i‖ ≤ ((n + M : ℕ) : ℝ) ^ Cb) {L : ℝ}
    (hnM : Real.log ((n : ℝ) + M) ≤ R) (hM : 1 ≤ M) (hR1 : 1 ≤ R) (hR4 : R ^ 4 ≤ L) (hLh : L / 2 ≤ h)
    (hcC : 0 < cC) (hCb : 0 ≤ Cb) (hh0 : h ≤ 2 * h₀)
    (hcard : (Fintype.card ι : ℝ) ≤ 7 * (n : ℝ) ^ 3 * (M : ℝ) ^ 2)
    (hL : farConst (multiIndexAbs k) Cb cC ≤ L) (left : Bool) :
    rnorm qr (fun i => orbProjSet M (if left then box lo hi else Λ \ cunion a lo n (min n ⌈h₀ ^ 4⌉₊)) *
        wdisp Wf γ k (-((if adj then Gᴴ else G) * (if adj then (V i)ᴴ else V i) * (if adj then Gᴴ else G))) *
        orbProjSet M (if left then Λ \ cunion a lo n (min n ⌈h₀ ^ 4⌉₊) else box lo hi)) ≤ 1 / 4 ∧
      cnorm qr (fun i => orbProjSet M (if left then box lo hi else Λ \ cunion a lo n (min n ⌈h₀ ^ 4⌉₊)) *
        wdisp Wf γ k (-((if adj then Gᴴ else G) * (if adj then (V i)ᴴ else V i) * (if adj then Gᴴ else G))) *
        orbProjSet M (if left then Λ \ cunion a lo n (min n ⌈h₀ ^ 4⌉₊) else box lo hi)) ≤ 1 / 4 := by
  have hR0 : 0 < R := by linarith
  have hL1 : 1 ≤ L := le_trans (one_le_pow₀ hR1) hR4
  have hh : 0 < h := by linarith
  have hsub' : box lo hi ⊆ cube a n := hΛ ▸ hsub
  have hside' : ∀ i, hi i - lo i + 1 = ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ) := fun i => hside i
  have hmem : ∀ x : Λ, x.1 ∈ cube a n := fun x => hΛ ▸ x.2
  have hsep1 : ∀ x y : Fin 3 → ℤ, x ∈ box lo hi → y ∈ Λ \ cunion a lo n (min n ⌈h₀ ^ 4⌉₊) →
      ⌈h₀ ^ 4⌉₊ < supDist x y := by
    intro x y hx hy
    rw [Finset.mem_sdiff] at hy
    exact far_sep hsub' hside' x y hx (hΛ ▸ hy.1) hy.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnM1 : 1 ≤ (n : ℝ) + M := by linarith
  have hnMe : (n : ℝ) + M ≤ Real.exp R := (Real.log_le_iff_le_exp (by linarith)).1 hnM
  have hh₀ : 0 ≤ h₀ := by linarith
  have hd : h ^ 4 / 16 ≤ ((⌈h₀ ^ 4⌉₊ : ℕ) : ℝ) := by
    have h1 : h ^ 4 ≤ (2 * h₀) ^ 4 := pow_le_pow_left₀ hh.le hh0 4
    have h2 := Nat.le_ceil (h₀ ^ 4)
    nlinarith
  have hcL : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by
    rw [Fintype.card_coe, hΛ, card_cube]
    push_cast
    ring
  have key := far_numeric (N := n) (Mr := M) (cL := (Fintype.card Λ : ℝ)) (ν := (n : ℝ) ^ multiIndexAbs k)
    (kk := multiIndexAbs k) hn0 (by positivity) hnMe hnM1 hR1 hR4 hLh hcC hCb hd hcard hcL rfl hL
  have hsmall : (Fintype.card ι : ℝ) * ((Fintype.card Λ * M : ℕ) : ℝ) ^ 2 *
      (R * (n : ℝ) ^ multiIndexAbs k * ((Fintype.card Λ : ℝ) ^ 2 * ((3 * R * h ^ 2) ^ 2 * ((n + M : ℕ) : ℝ) ^ Cb *
        Real.exp (-(cC * ((⌈h₀ ^ 4⌉₊ : ℕ) : ℝ) / (R ^ 3 * h ^ 2)))))) ^ 2 ≤ 1 / 16 := by
    have e1 : ((Fintype.card Λ * M : ℕ) : ℝ) = (Fintype.card Λ : ℝ) * M := by push_cast; ring
    have e2 : ((n + M : ℕ) : ℝ) = (n : ℝ) + M := by push_cast; ring
    rw [e1, e2]
    exact key
  refine far_small hq hW0 hW hγ k (ν := (n : ℝ) ^ multiIndexAbs k)
    (fun x y => abs_mono_le_of_mem_cube (hmem x) (hmem y) k) _ _ (by positivity) (by positivity) hcC.le
    (by positivity) (fun x y => ?_) (fun i x y hne => ?_) (fun i => ?_) ⌈h₀ ^ 4⌉₊ _ _ (fun x y hx hy => ?_) hsmall
  · cases adj
    · exact hcomb x y
    · exact combes_conjTranspose hcomb x y
  · cases adj
    · exact supDist_le_one_of_mono fun j hj => hVr i x y hne j hj
    · have hne' : block (V i) y x ≠ 0 := by
        intro h0
        apply hne
        simp only [ite_true]
        rw [block_conjTranspose, h0, conjTranspose_zero]
      rw [QD.Lib.SupDist.supDist_comm]
      exact supDist_le_one_of_mono fun j hj => hVr i y x hne' j hj
  · cases adj
    · exact hVn i
    · simp only [ite_true]
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hVn i
  · cases left
    · simp only [Bool.false_eq_true, ite_false] at hx hy
      rw [QD.Lib.SupDist.supDist_comm]
      exact hsep1 y.1 x.1 hy hx
    · simp only [ite_true] at hx hy
      exact hsep1 x.1 y.1 hx hy

end QD.Schatten
