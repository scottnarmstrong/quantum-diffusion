module

public import QD.Proofs.M8Distances.LeftGood
public import QD.Lib.ClauseSetOpen

/-!
# Lemma 13.8, the assembly: strict bounds persist to the right (the step `hopen` of `all_sides_good`)

`GoodLt` is `Good` with strict inequalities. Its four bounds are open conditions in `(t, g, G)` (`isOpen_goodLt`: the blocks, `distSame`
and the displacement errors are continuous, the premise `h̃ ≤ 2h` is closed, and `distFromWalk < K` is open by
`QD.Lib.ClauseSetOpen.isOpen_distFromWalk_lt`). Just right of `t` the comparison path and its left values are the continuous Hermitian
path `Ĥ_u + ∑_{s' ≤ t} Ỹ'_{s'}` (`eventually_comparisonPath_right`), whose upper solution is continuous
(`QD.Lib.ClauseSetOpen.exists_continuous_upper`, from Proposition 5.1) and unique. Hence strict bounds at `t⁺` give the bounds at both
sides
of every `u` in a right neighbourhood of `t` (`eventually_good_right`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal

namespace QD.M8Distances

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The four bounds of `Good` with strict inequalities. -/
def GoodLt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (G₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ)
    (j : ℕ) (g : Λ → ℂ) : Prop :=
  let z := M8.param E ℓ j
  let G := shiftedResolvent H S t z g
  (∀ x y : Λ, matOpNorm (block (G - G₀) x y) < ℓin ^ (-0.02 : ℝ)) ∧
    distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) <
      ENNReal.ofReal K ∧
    distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) < K ∧
    (heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
      ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
        (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) < 1 / 2)

lemma GoodLt.good {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin K : ℝ} {G₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {t : ℝ} {j : ℕ} {g : Λ → ℂ} (h : GoodLt S 𝒬 E ℓ ℓin K G₀ H t j g) : Good S 𝒬 E ℓ ℓin K G₀ H t j g :=
  ⟨fun x y => (h.1 x y).le, h.2.1.le, h.2.2.1.le, fun hp i => (h.2.2.2 hp i).le⟩

section Open

variable {P : Type*} [TopologicalSpace P]

/-- The displacement error is continuous along continuous times and matrices with `1 - t + η > 0`. -/
lemma continuous_displacementError {η : ℝ} {θ : P → ℝ} {X K : P → Matrix Λ Λ ℂ} (hθ : Continuous θ)
    (hpos : ∀ x, 0 < 1 - θ x + η) (hX : Continuous X) (hK : Continuous K) (i : Fin 3) :
    Continuous fun x => displacementError (1 - θ x) η i (X x) (K x) := by
  have hh : Continuous fun x => heightLength (1 - θ x) η :=
    continuous_iff_continuousAt.2 fun x => (continuousAt_heightLength (hpos x)).comp (f := θ) hθ.continuousAt
  have hne : ∀ x, heightLength (1 - θ x) η ≠ 0 := fun x => (heightLength_pos (hpos x)).ne'
  have hc : Continuous fun x => ((heightLength (1 - θ x) η : ℝ) : ℂ) := Complex.continuous_ofReal.comp hh
  have hent : ∀ a b : Λ, Continuous fun x =>
      (((a.1 i - b.1 i : ℤ) : ℂ) / (heightLength (1 - θ x) η : ℂ)) ^ Numbers.displacementPower * (X x - K x) a b :=
    fun a b => ((continuous_const.div hc fun x => Complex.ofReal_ne_zero.2 (hne x)).pow _).mul
      ((hX.sub hK).matrix_elem a b)
  unfold displacementError
  exact (hh.rpow_const fun x => Or.inl (hne x)).mul (continuous_matOpNorm.comp (continuous_matrix fun a b => hent a b))

/-- **The strict bounds are open** along continuous times in `[0, 1)`, trace fields and resolvents. -/
lemma isOpen_goodLt {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {E ℓ ℓin K : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ} (hz : 0 < (M8.param E ℓ j).im)
    {θ : P → ℝ} {H : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : P → Λ → ℂ} (hθ : Continuous θ) (hθ0 : ∀ x, 0 ≤ θ x)
    (hθ1 : ∀ x, θ x < 1) (hg : Continuous g)
    (hG : Continuous fun x => shiftedResolvent (H x) (walkMatrix c Λ) (θ x) (M8.param E ℓ j) (g x)) :
    IsOpen {x | GoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (H x) (θ x) j (g x)} := by
  obtain ⟨B, hSB, hB, -, -, hpsd, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  set z := M8.param E ℓ j with hzdef
  have hk1 : Continuous fun x => walkKernel (walkMatrix c Λ) (θ x) (scStieltjes z) (scStieltjes z) :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_kernels hc hdeg hz (hθ0 x) (hθ1 x).le).1.comp (f := θ) hθ.continuousAt
  have hk2 : Continuous fun x => walkKernel (walkMatrix c Λ) (θ x) (scStieltjes z) (scStieltjes (conj z)) :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_kernels hc hdeg hz (hθ0 x) (hθ1 x).le).2.comp (f := θ) hθ.continuousAt
  have hh : ∀ η : ℝ, 0 ≤ η → Continuous fun x => heightLength (1 - θ x) η := fun η hη =>
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_heightLength (by linarith [hθ1 x])).comp (f := θ) hθ.continuousAt
  have hblk : IsOpen {x | ∀ a b : Λ, matOpNorm (block (shiftedResolvent (H x) (walkMatrix c Λ) (θ x) z (g x) - G₀) a b) <
      ℓin ^ (-0.02 : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_lt (continuous_matOpNorm.comp ((continuous_block a b).comp (hG.sub continuous_const))) continuous_const
  have hsame : IsOpen {x | distSame (1 - θ x) z.im (twoRes (shiftedResolvent (H x) (walkMatrix c Λ) (θ x) z (g x))
      (shiftedResolvent (H x) (walkMatrix c Λ) (θ x) z (g x))) (walkKernel (walkMatrix c Λ) (θ x) (scStieltjes z)
        (scStieltjes z)) < K} := by
    unfold distSame
    exact isOpen_lt (((continuous_const.sub hθ).add continuous_const).mul
      (continuous_matOpNorm.comp ((continuous_twoRes.comp hG).sub hk1))) continuous_const
  have hdisp : IsOpen {x | heightLength (1 - θ x) 0 ≤ 2 * heightLength (1 - θ x) z.im →
      ∀ i : Fin 3, displacementError (1 - θ x) z.im i (twoRes (shiftedResolvent (H x) (walkMatrix c Λ) (θ x) z (g x))
        (shiftedResolvent (H x) (walkMatrix c Λ) (θ x) z (g x))ᴴ)
        (walkKernel (walkMatrix c Λ) (θ x) (scStieltjes z) (scStieltjes (conj z))) < 1 / 2} := by
    have e : ∀ (p : P → Prop) (q : P → Prop), {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := fun p q => by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    rw [e]
    refine (isClosed_le (hh 0 le_rfl) (continuous_const.mul (hh _ hz.le))).isOpen_compl.union ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_displacementError hθ (fun x => by linarith [hθ1 x])
      (continuous_twoRes_adj.comp hG) hk2 i) continuous_const
  exact hblk.inter ((QD.Lib.ClauseSetOpen.isOpen_distFromWalk_lt hSB hB hpsd 𝒬 K hz hθ hθ1 hg hG hk2).inter
    (hsame.inter hdisp))

end Open

variable {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Just right of `t`, the comparison path and its left values are `Ĥ_u + ∑_{s' ≤ t} Ỹ'_{s'}`. -/
lemma eventually_comparisonPath_right (hL : 1 ≤ ℓin) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t,
      M8.comparisonPath ℓ ℓin Hhat Ytilde u =
          Hhat u + ∑ s' ∈ (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t), Ytilde s' ∧
        M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u =
          Hhat u + ∑ s' ∈ (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t), Ytilde s' := by
  set C := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset with hC
  have h1 : ∀ᶠ u in 𝓝[>] t, ∀ s ∈ C.filter (t < ·), u < s := by
    refine (eventually_all_finset _).2 fun s hs => ?_
    exact nhdsWithin_le_nhds (gt_mem_nhds (Finset.mem_filter.1 hs).2)
  filter_upwards [h1, self_mem_nhdsWithin] with u hu hut
  have hut' : t < u := hut
  have key : ∀ s ∈ C, (s ≤ u ↔ s ≤ t) ∧ (s < u ↔ s ≤ t) := by
    intro s hs
    have hn : s ≤ t ∨ u < s := by
      rcases le_or_gt s t with h | h
      · exact Or.inl h
      · exact Or.inr (hu s (Finset.mem_filter.2 ⟨hs, h⟩))
    rcases hn with h | h
    · exact ⟨⟨fun _ => h, fun _ => h.trans hut'.le⟩, ⟨fun _ => h, fun _ => h.trans_lt hut'⟩⟩
    · exact ⟨⟨fun h' => absurd h' (not_le.2 h), fun h' => absurd (h'.trans hut'.le) (not_le.2 h)⟩,
        ⟨fun h' => absurd h' (not_lt.2 h.le), fun h' => absurd (h'.trans hut'.le) (not_le.2 h)⟩⟩
  rw [QD.Lib.M8Path.comparisonPath_eq hL, QD.Lib.M8Path.comparisonPathLeft_eq hL, ← hC]
  exact ⟨congrArg _ (Finset.sum_congr (Finset.filter_congr fun s hs => (key s hs).1) fun _ _ => rfl),
    congrArg _ (Finset.sum_congr (Finset.filter_congr fun s hs => (key s hs).2) fun _ _ => rfl)⟩

/-- **Strict bounds persist to the right.** If the strict bounds hold at `t⁺` for the upper solutions there, the bounds hold at both
sides of every `u` just right of `t`, for every upper solution. -/
theorem eventually_good_right (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {E K : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ} (hz : 0 < (M8.param E ℓ j).im)
    (hL : 1 ≤ ℓin) (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlt : ∀ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) g →
      GoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPath ℓ ℓin Hhat Ytilde t) t j g) :
    ∀ᶠ u in 𝓝[>] t,
      (∀ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u (M8.param E ℓ j) g →
        Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPath ℓ ℓin Hhat Ytilde u) u j g) ∧
      (∀ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u (M8.param E ℓ j) g →
        Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) u j g) := by
  set Cs := ∑ s' ∈ (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t), Ytilde s' with hCs
  have hCsH : Cs.IsHermitian := by
    refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
      fun s hs => hY s ?_
    exact (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.1 (Finset.mem_filter.1 hs).1
  set Hf : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => Hhat u + Cs with hHf
  have hHfc : Continuous Hf := hHc.add continuous_const
  have hHfh : ∀ u, (Hf u).IsHermitian := fun u => (hHh u).add hCsH
  set θ : ℝ → ℝ := fun u => max 0 (min u ((1 + t) / 2)) with hθ
  have hθc : Continuous θ := continuous_const.max (continuous_id.min continuous_const)
  have hθ0 : ∀ u, 0 ≤ θ u := fun u => le_max_left _ _
  have hθ1 : ∀ u, θ u < 1 := fun u => max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨gf, hgc, hgs, hgu⟩ := QD.Lib.ClauseSetOpen.exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM hz hHfc hθc
    hHfh hθ0 fun u => (hθ1 u).le
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hGc : Continuous fun u => shiftedResolvent (Hf u) (walkMatrix c Λ) (θ u) (M8.param E ℓ j) (gf u) :=
    continuous_iff_continuousAt.2 fun u =>
      (continuousAt_shiftedResolvent (hgs u).2.1.1).comp (f := fun u => (Hf u, θ u, gf u))
        (hHfc.prodMk (hθc.prodMk hgc)).continuousAt
  have hθt : θ t = t := by
    have : min t ((1 + t) / 2) = t := min_eq_left (by linarith)
    simp only [θ, this, max_eq_right ht0]
  have hPt : M8.comparisonPath ℓ ℓin Hhat Ytilde t = Hf t := QD.Lib.M8Path.comparisonPath_eq hL t
  have hmem : t ∈ {u | GoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (Hf u) (θ u) j (gf u)} := by
    have hs := hgs t
    rw [hθt, ← hPt] at hs
    change GoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (Hf t) (θ t) j (gf t)
    rw [hθt, ← hPt]
    exact hlt _ hs
  have hev1 : ∀ᶠ u in 𝓝[>] t, GoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (Hf u) (θ u) j (gf u) :=
    nhdsWithin_le_nhds ((isOpen_goodLt hc' hdeg 𝒬 hz hθc hθ0 hθ1 hgc hGc).mem_nhds hmem)
  have hev2 : ∀ᶠ u in 𝓝[>] t, θ u = u := by
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by linarith : t < (1 + t) / 2)), self_mem_nhdsWithin] with u hu hut
    have hut' : t < u := hut
    simp only [θ, min_eq_left hu.le, max_eq_right (ht0.trans hut'.le)]
  filter_upwards [hev1, hev2, eventually_comparisonPath_right (Hhat := Hhat) (Ytilde := Ytilde) hL t] with u h1 h2 h3
  rw [h2] at h1
  have hsol : ∀ g, IsUpperSolution (Hf u) (walkMatrix c Λ) u (M8.param E ℓ j) g → g = gf u := fun g hg =>
    hgu u g (h2.symm ▸ hg)
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [h3.1] at hg ⊢
    rw [hsol g hg]
    exact h1.good
  · rw [h3.2] at hg ⊢
    rw [hsol g hg]
    exact h1.good

end QD.M8Distances
