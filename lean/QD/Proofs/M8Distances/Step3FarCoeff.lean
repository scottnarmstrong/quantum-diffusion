module

public import QD.Proofs.M8Distances.Step3LocGeom
public import QD.Proofs.M8Distances.CircLocApply
public import QD.Statements.M3.M2Locality

/-!
# Lemma 13.8, Step 3: the far coefficients of `C°` from Lemma 7.10 (proof of Lemma 13.8)

"the coefficients outside the enlargements are `≤ ℓ_in^{-10⁵C_vol}` by Lemma 7.10". `farCoeff_of_live` applies
`QD.M2Locality.Stmt` at the conjugate pair (`E₁ = E₂ = E`, `η > 0`, `up₁ = true`, `up₂ = false`, `gf = fun _ => g`) at one time
`t ≤ s'`, given its factor hypotheses (`M ≤ 𝖶^K`, `‖G‖ ≤ 𝖶^K`, the band approximation of `G` at accuracy `𝖶^{-q}`, the four
`NormInvAt`, `Δ + τ'v_* ≠ 0`, `‖T‖ ≤ 𝖶^K`): for a grouping `assign` of the roots whose enlargements `U k` contain the ball of
radius `D_𝒬 = C_p(b' + b_𝒬)(1 + log 𝖶)^C` around the site of every root of group `k`, the noise entries of `C°` in a direction `ι`
off `U (assign ι.root)²` are `≤ 𝖶^{-p}` (`ι ∈ directionSet ι.root`), and the entries of the group drift off `U k²` are
`≤ |Root Λ| 𝖶^{-p}`: the hypotheses `hN`, `hD` of `circLoc_tail` at one time.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A direction belongs to the direction set of its root. -/
lemma mem_directionSet_root (ι : CubeDirection Λ M) : ι ∈ M7.directionSet ι.root :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

/-- **The far coefficients of `C°` at one time** (from Lemma 7.10). See the module docstring. -/
theorem farCoeff_of_live (hLocal : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
    ∀ E η : ℝ, E ∈ Icc a b → 0 < η → η ≤ 1 → ∀ t s' : ℝ, 0 ≤ t → t ≤ s' → s' ≤ 1 →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian →
      M4.IsStabilityBranch H' (walkMatrix c Λ) t ⟨E, η⟩ g → ∀ (𝒢 : Finpartition Λ) (b' : ℝ), 1 ≤ b' →
    let S := walkMatrix c Λ
    let ζ : ℂ := ⟨E, η⟩
    let mz : ℂ := scStieltjes ζ
    let G := shiftedResolvent H' S t ζ g
    let Δ := specGap ζ (conj ζ)
    let vs := vStarPair mz (conj mz)
    matOpNorm G ≤ Wt ^ K → M3.HasBlockSumBandApprox b' (Wt ^ (-q)) G →
    NormInvAt Wt K A (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) →
    NormInvAt Wt K A (1 - ((1 - t : ℝ) : ℂ) • (twoRes Gᴴ Gᴴ * cplx S)) →
    NormInvAt Wt K A (1 - ((s' - t : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) →
    NormInvAt Wt K A (1 - ((s' - t : ℝ) : ℂ) • (cplx S * twoRes G Gᴴ)) →
    Δ + ((1 - s' : ℝ) : ℂ) * vs ≠ 0 →
    matOpNorm (transformT (cellAverage 𝒢) (1 - s') Δ vs (M7.contPoint S t s' G Gᴴ).1) ≤ Wt ^ K →
    ∀ {N : ℕ} (assign : Root Λ → Fin N) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ (r : Root Λ) (x : Λ),
        (supDist x.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C → x.1 ∈ U (assign r)) →
    (∀ (ι : CubeDirection Λ M) (x y : Λ), ¬(x.1 ∈ U (assign ι.root) ∧ y.1 ∈ U (assign ι.root)) →
      ‖M7.centredCircNoise S (cellAverage 𝒢) Δ vs t s' G Gᴴ ι x y‖ ≤ Wt ^ (-p)) ∧
    (∀ (k : Fin N) (x y : Λ), ¬(x.1 ∈ U k ∧ y.1 ∈ U k) →
      ‖(∑ r ∈ Finset.univ.filter (assign · = k), M7.centredCircRootDrift S (cellAverage 𝒢) Δ vs t s' G Gᴴ r) x y‖ ≤
        Fintype.card (Root Λ) * Wt ^ (-p)) := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := hLocal cstar hc0 hc1 a b ha hab hb K A hK hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun Wt hW n Λ hΛ c hc hdeg M hM hMK E η hE hη hη1 t s' ht0 hts hs1 H' g hH hbr 𝒢 b'
    hb' => ?_⟩
  intro S ζ mz G Δ vs hGn hband hN₁ hN₂ hR₁ hR₂ hΔ hT N assign U hU
  have h1 := h Wt hW n Λ hΛ c hc hdeg M hM hMK E E η hE hE hη.le hη1 true false (fun h => by cases h) t s' ht0 hts hs1
    H' (fun _ => g) hH 𝒢 b' hb'
    (fun ζ' hζ' => by
      rcases hζ' with rfl | hζ'
      · exact ⟨hbr, hGn, hband⟩
      · rw [mem_singleton_iff] at hζ'
        subst hζ'
        exact ⟨hbr, hGn, hband⟩)
    (fun G' hG' => by
      rcases hG' with rfl | hG'
      · exact hN₁
      · rw [mem_singleton_iff] at hG'
        subst hG'
        exact hN₂)
    hR₁ hR₂
  have hloc : ∀ r : Root Λ,
      (∀ ι ∈ M7.directionSet r, ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 →
        (supDist x.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C ∧
        (supDist y.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C) ∧
        matOpNorm (M7.centredCircNoise S (cellAverage 𝒢) Δ vs t s' G Gᴴ ι - Z') ≤ Wt ^ (-p)) ∧
      ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 →
        (supDist x.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C ∧
        (supDist y.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C) ∧
        matOpNorm (M7.centredCircRootDrift S (cellAverage 𝒢) Δ vs t s' G Gᴴ r - Z') ≤ Wt ^ (-p) := fun r => by
    have hl := (h1 r).2 (by decide) (by simpa only [Bool.false_eq_true, ↓reduceIte, hη] using hΔ)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, hη] using hT)
    simp only [Bool.false_eq_true, ↓reduceIte, hη] at hl
    exact ⟨hl.1, hl.2.1⟩
  refine ⟨fun ι x y hxy => norm_entry_le_of_loc_root ((hloc ι.root).1 ι (mem_directionSet_root ι)) (hU ι.root) hxy,
    fun k x y hxy => ?_⟩
  refine (QD.Lib.M8DistBand.norm_sum_apply_le_card_mul fun r hr => norm_entry_le_of_loc_root (hloc r).2 (hU r) ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) (Real.rpow_nonneg (by linarith) _))
  rw [(Finset.mem_filter.1 hr).2]
  exact hxy

end QD.M8Distances
