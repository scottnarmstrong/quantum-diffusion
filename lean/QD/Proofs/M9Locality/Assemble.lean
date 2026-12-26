module

public import QD.Proofs.M9Locality.Gauss

/-!
# Lemma 14.10: the union bound over the groups and the angles, and the sum along the path

"A union bound gives the stated loss" (proof of Lemma 14.10) and "Integrate along the rotation",
  here as a sum over the steps of the mesh.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

open QD.Lib.CoordLaw

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The angle number `k` of the mesh of `K` equal steps of `[0, π/2]`. -/
noncomputable def angle (K k : ℕ) : ℝ := k * Real.pi / (2 * K)

lemma angle_zero (K : ℕ) : angle K 0 = 0 := by simp [angle]

lemma angle_last {K : ℕ} (hK : 0 < K) : angle K K = Real.pi / 2 := by
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  unfold angle
  field_simp

lemma angle_middle {k : ℕ} (hk : 0 < k) : angle (2 * k) k = Real.pi / 4 := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  unfold angle
  push_cast
  field_simp
  ring

/-- The sum of the changes along the mesh. -/
lemma near_of_steps {K : ℕ} {Q : Finset (Fin 3 → ℤ)} {ρ ε : ℝ} (f : ℕ → Matrix Λ Λ ℂ)
    (h : ∀ k < K, Near Subtype.val Q ρ ε (f (k + 1) - f k)) : Near Subtype.val Q ρ (K * ε) (f 0 - f K) := by
  intro x y hxy
  rw [← norm_neg, ← Matrix.neg_apply, neg_sub, ← Finset.sum_range_sub f, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk) x y hxy).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A change which is small away from `Q` is localized within an enlargement of `Q`. -/
lemma localized_of_near {Q : Finset (Fin 3 → ℤ)} {ρ r ε B η : ℝ} {Y : Matrix Λ Λ ℂ} (h : Near Subtype.val Q ρ ε Y)
    (hρ : ρ ≤ r) (hε : 0 ≤ ε) (hc : (Fintype.card Λ : ℝ) ≤ B) (hη : B * ε ≤ η) :
    IsLocalizedWithin (enlargeSites Λ Q r) η Y := by
  refine le_trans ?_ hη
  refine norm_le_of_bd (fun x y => ?_) hε hc
  rw [Matrix.sub_apply, restrictSites, Matrix.of_apply]
  split_ifs with hxy
  · rwa [sub_self, norm_zero]
  rw [sub_zero]
  refine h x y ?_
  have far : ∀ z : Λ, z.1 ∉ enlargeSites Λ Q r → Far Subtype.val Q ρ z := by
    intro z hz q hq
    by_contra hcon
    exact hz (Finset.mem_filter.2 ⟨z.2, q, hq, (not_lt.1 hcon).trans hρ⟩)
  rcases not_and_or.1 hxy with hx | hy
  · exact Or.inl (far x hx)
  · exact Or.inr (far y hy)

/-- The probability that some input of the rotations of the groups fails to be good. -/
lemma measure_bad_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ≥0}
    {w : Ω → CubeDirection Λ M → ℝ} (hw : MeasurePreserving w P (coordLaw Λ M t))
    {good : Set (CubeDirection Λ M → ℝ)} (hgood : MeasurableSet good) {p : ℝ≥0∞} (hp : P {ω | w ω ∉ good} ≤ p)
    (𝒬 : Finset (Finset (Fin 3 → ℤ))) (K : ℕ) :
    (P.prod P) {ωω | ¬ ∀ Q ∈ 𝒬, ∀ k ∈ Finset.range (K + 1), rotC Q (angle K k) (w ωω.1) (w ωω.2) ∈ good} ≤
      (𝒬.card * (K + 1) : ℕ) * p := by
  have one : ∀ (Q : Finset (Fin 3 → ℤ)) (u : ℝ),
      (P.prod P) {ωω | rotC Q u (w ωω.1) (w ωω.2) ∉ good} ≤ p := by
    intro Q u
    have h := (map_rotC (Λ := Λ) (M := M) t Q u).comp (hw.prod hw)
    have h1 := h.measure_preimage hgood.compl.nullMeasurableSet
    have h2 := hw.measure_preimage hgood.compl.nullMeasurableSet
    exact (h1.trans h2.symm).le.trans hp
  have hsub : {ωω : Ω × Ω | ¬ ∀ Q ∈ 𝒬, ∀ k ∈ Finset.range (K + 1), rotC Q (angle K k) (w ωω.1) (w ωω.2) ∈ good} ⊆
      ⋃ Q ∈ 𝒬, ⋃ k ∈ Finset.range (K + 1), {ωω | rotC Q (angle K k) (w ωω.1) (w ωω.2) ∉ good} := by
    intro ωω h
    simp only [Set.mem_iUnion]
    change ¬ ∀ Q ∈ 𝒬, ∀ k ∈ Finset.range (K + 1), rotC Q (angle K k) (w ωω.1) (w ωω.2) ∈ good at h
    push Not at h
    obtain ⟨Q, hQ, k, hk, h⟩ := h
    exact ⟨Q, hQ, k, hk, h⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun Q _ => (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k _ => one Q (angle K k))).trans_eq ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, smul_smul, nsmul_eq_mul]

/-- The assembly: if consecutive inputs of the rotation with branches satisfying `Bnd` give quantities whose differences are
small away from the group, then outside the union bound every replacement is localized. -/
lemma assemble {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ≥0}
    {w : Ω → CubeDirection Λ M → ℝ} (hw : MeasurePreserving w P (coordLaw Λ M t))
    (S : Matrix Λ Λ ℝ) (𝒬 : Finset (Finset (Fin 3 → ℤ))) (h : ℕ) (hh : 0 < h)
    (Bnd : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → (Λ → ℂ) → Prop)
    (Quant : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → (Λ → ℂ) → Fin 4 → Matrix Λ Λ ℂ)
    (hcl : IsClosed {H | ∃ g₁ g₂, Bnd H g₁ g₂}) {B r ρ ε η D cN n : ℝ}
    (hstep : ∀ Q ∈ 𝒬, ∀ v v' : CubeDirection Λ M → ℝ, ∀ g g' : ℕ → Λ → ℂ,
      (∀ k ≤ 2 * h, Bnd (coordMatrix S (rotC Q (angle (2 * h) k) v v')) (g k) (g' k)) → ∀ k < 2 * h, ∀ j,
        Near Subtype.val Q ρ ε
          (Quant (coordMatrix S (rotC Q (angle (2 * h) (k + 1)) v v')) (g (k + 1)) (g' (k + 1)) j -
            Quant (coordMatrix S (rotC Q (angle (2 * h) k) v v')) (g k) (g' k) j))
    (hρ : ρ ≤ r) (hε : 0 ≤ ε) (hc : (Fintype.card Λ : ℝ) ≤ B) (hη : B * ((2 * h : ℕ) * ε) ≤ η)
    (hn : 0 < n) (hcount : ((𝒬.card * (2 * h + 1) : ℕ) : ℝ) ≤ n ^ cN)
    (hp : P {ω | ¬ ∃ g₁ g₂ : Λ → ℂ, Bnd (coordMatrix S (w ω)) g₁ g₂} ≤ ENNReal.ofReal (n ^ (-D))) :
    (P.prod P) {ωω | ¬ ∀ Q ∈ 𝒬, ∀ g₁ g₂ g₁' g₂' : Λ → ℂ,
        Bnd (coordMatrix S (w ωω.1)) g₁ g₂ →
        Bnd (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' →
        ∀ j : Fin 4, IsLocalizedWithin (enlargeSites Λ Q r) η
          (Quant (coordMatrix S (w ωω.1)) g₁ g₂ j - Quant (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' j)} ≤
      ENNReal.ofReal (n ^ (cN - D) + n ^ (-D)) := by
  set good : Set (CubeDirection Λ M → ℝ) := {v | ∃ g₁ g₂, Bnd (coordMatrix S v) g₁ g₂} with hgd
  have hgood : MeasurableSet good := by
    have hc : Continuous fun v : CubeDirection Λ M → ℝ => coordMatrix S v := by
      unfold coordMatrix
      exact continuous_finsetSum _ fun ι _ =>
        (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const
    exact (hcl.preimage hc).measurableSet
  have hbad := measure_bad_le hw hgood (p := ENNReal.ofReal (n ^ (-D))) hp 𝒬 (2 * h)
  have hsub : {ωω : Ω × Ω | ¬ ∀ Q ∈ 𝒬, ∀ g₁ g₂ g₁' g₂' : Λ → ℂ,
        Bnd (coordMatrix S (w ωω.1)) g₁ g₂ →
        Bnd (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' →
        ∀ j : Fin 4, IsLocalizedWithin (enlargeSites Λ Q r) η
          (Quant (coordMatrix S (w ωω.1)) g₁ g₂ j - Quant (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' j)} ⊆
      {ωω | ¬ ∀ Q ∈ 𝒬, ∀ k ∈ Finset.range (2 * h + 1), rotC Q (angle (2 * h) k) (w ωω.1) (w ωω.2) ∈ good} := by
    intro ωω hω hall
    refine hω fun Q hQ g₁ g₂ g₁' g₂' b b' j => ?_
    set v := w ωω.1
    set v' := w ωω.2
    have hK : 0 < 2 * h := by omega
    have e0 : rotC Q (angle (2 * h) 0) v v' = v := by rw [angle_zero, rotC_zero]
    have eK : rotC Q (angle (2 * h) (2 * h)) v v' = replaceCoords Q v v' := by rw [angle_last hK, rotC_half_pi]
    have ex : ∀ k, ∃ g g' : Λ → ℂ, k ≤ 2 * h →
        Bnd (coordMatrix S (rotC Q (angle (2 * h) k) v v')) g g' ∧ (k = 0 → g = g₁ ∧ g' = g₂) ∧
          (k = 2 * h → g = g₁' ∧ g' = g₂') := by
      intro k
      by_cases h0 : k = 0
      · refine ⟨g₁, g₂, fun _ => ⟨?_, fun _ => ⟨rfl, rfl⟩, fun e => ?_⟩⟩
        · rw [h0, e0]; exact b
        · omega
      by_cases h1 : k = 2 * h
      · refine ⟨g₁', g₂', fun _ => ⟨?_, fun e => absurd e h0, fun _ => ⟨rfl, rfl⟩⟩⟩
        rw [h1, eK]; exact b'
      by_cases h2 : k ≤ 2 * h
      · obtain ⟨g, g', hg⟩ := hall Q hQ k (Finset.mem_range.2 (by omega))
        exact ⟨g, g', fun _ => ⟨hg, fun e => absurd e h0, fun e => absurd e h1⟩⟩
      · exact ⟨g₁, g₂, fun e => absurd e h2⟩
    choose g g' hg using ex
    have hs := near_of_steps (K := 2 * h) (Q := Q) (ρ := ρ) (ε := ε)
      (fun k => Quant (coordMatrix S (rotC Q (angle (2 * h) k) v v')) (g k) (g' k) j)
      (fun k hk => hstep Q hQ v v' g g' (fun i hi => (hg i hi).1) k hk j)
    rw [(hg 0 (Nat.zero_le _)).2.1 rfl |>.1, (hg 0 (Nat.zero_le _)).2.1 rfl |>.2, (hg _ le_rfl).2.2 rfl |>.1,
      (hg _ le_rfl).2.2 rfl |>.2, e0, eK] at hs
    exact localized_of_near hs hρ (mul_nonneg (Nat.cast_nonneg _) hε) hc hη
  refine (measure_mono hsub).trans (hbad.trans ?_)
  have h1 : ((𝒬.card * (2 * h + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (n ^ (-D)) ≤ ENNReal.ofReal (n ^ (cN - D)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), sub_eq_add_neg, Real.rpow_add hn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hn.le _))
  exact h1.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.rpow_nonneg hn.le _)))

end QD.M9Locality
