module

public import QD.Proofs.Rowslattice.Blocks
public import QD.Lib.ResolventLipschitz
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proposition 18.2: the boundary comparison at every point, and the boundary blocks

The condition `BoundaryOk` of `goodSet` is imposed at the rational points of `[a, b] × (0, η₀]`. On the good matrices the
resolvent entries are continuous off the real axis (`QD.Lib.ResolventLipschitz`), so it holds at every point; letting the height
go to `0` gives (15.2) for every boundary block: `‖B_{xy}(E) - G_{xy}(E + iη₀)‖ ≤ δ` (proof of Proposition 18.2).
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

lemma continuousAt_resBlk {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z : ℂ} (hz : z.im ≠ 0) (x y : Site) :
    ContinuousAt (fun w => resBlk w x y h) z := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  refine continuousAt_pi.2 fun o => continuousAt_pi.2 fun o' => ?_
  exact (QD.Lib.ResolventLipschitz.continuousOn_res g (x, o) (y, o')).continuousAt (hopen.mem_nhds hz)

/-- Rationals in `[0, 1]` approaching a point of `[0, 1]` from below. -/
lemma tendsto_floor_rat {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (((⌊((n : ℝ) + 1) * t⌋₊ : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 t) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop ht).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  push_cast
  rw [mul_comm]

/-- Rationals in `(0, 1]` approaching a point of `(0, 1]` from above. -/
lemma tendsto_ceil_rat {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => (((⌈((n : ℝ) + 1) * u⌉₊ : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 u) := by
  have h1 := (tendsto_nat_ceil_mul_div_atTop hu).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  push_cast
  rw [mul_comm]

/-- **The boundary comparison at every point** of `[a, b] × (0, η₀]`. -/
lemma boundaryOk_at {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {a b η₀ δ : ℝ} {S : Finset Site} (hab : a ≤ b)
    (hη₀ : 0 < η₀) (hB : BoundaryOk a b η₀ δ S h) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) {E η : ℝ}
    (hE : E ∈ Set.Icc a b) (hη : η ∈ Set.Ioc 0 η₀) :
    matOpNorm (resBlk ((E : ℂ) + (η : ℂ) * Complex.I) x y h - resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y h) ≤ δ := by
  obtain ⟨t, ht0, ht1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a + t * (b - a) = E := by
    rcases hab.lt_or_eq with hlt | heq
    · refine ⟨(E - a) / (b - a), div_nonneg (by linarith [hE.1]) (by linarith), ?_, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith [hE.2]
      · field_simp
        ring
    · subst heq
      exact ⟨0, le_rfl, zero_le_one, by linarith [hE.1, hE.2]⟩
  set u := η / η₀ with hu
  have hu0 : 0 < u := div_pos hη.1 hη₀
  have hu1 : u ≤ 1 := (div_le_one hη₀).2 hη.2
  have hηu : η = u * η₀ := by rw [hu, div_mul_cancel₀ _ hη₀.ne']
  set tn : ℕ → ℚ := fun n => (⌊((n : ℝ) + 1) * t⌋₊ : ℚ) / ((n : ℚ) + 1)
  set un : ℕ → ℚ := fun n => (⌈((n : ℝ) + 1) * u⌉₊ : ℚ) / ((n : ℚ) + 1)
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have htn0 : ∀ n, 0 ≤ tn n := fun n => by positivity
  have htn1 : ∀ n, tn n ≤ 1 := fun n => by
    have k : ((⌊((n : ℝ) + 1) * t⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) + 1 :=
      (Nat.floor_le (by have := hn1 n; positivity)).trans (by nlinarith [hn1 n])
    have : ((tn n : ℚ) : ℝ) ≤ 1 := by
      simp only [tn]
      push_cast
      rw [div_le_one (hn1 n)]
      exact k
    exact_mod_cast this
  have hun0 : ∀ n, 0 < un n := fun n => by
    have k : (0 : ℝ) < (⌈((n : ℝ) + 1) * u⌉₊ : ℕ) :=
      lt_of_lt_of_le (mul_pos (hn1 n) hu0) (Nat.le_ceil _)
    have : (0 : ℝ) < ((un n : ℚ) : ℝ) := by
      simp only [un]
      push_cast
      exact div_pos k (hn1 n)
    exact_mod_cast this
  have hun1 : ∀ n, un n ≤ 1 := fun n => by
    have k : ((⌈((n : ℝ) + 1) * u⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have : ((n : ℝ) + 1) * u ≤ ((n + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith [hn1 n]
      have k' : ⌈((n : ℝ) + 1) * u⌉₊ ≤ n + 1 := Nat.ceil_le.2 this
      exact_mod_cast k'
    have : ((un n : ℚ) : ℝ) ≤ 1 := by
      simp only [un]
      push_cast
      rw [div_le_one (hn1 n)]
      exact k
    exact_mod_cast this
  have hT := tendsto_floor_rat ht0
  have hU := tendsto_ceil_rat hu0.le
  set F : ℂ → ℂ → ℝ := fun z z' => matOpNorm (resBlk z x y h - resBlk z' x y h)
  have hz : ∀ (E' η' : ℝ), 0 < η' → ((E' : ℂ) + (η' : ℂ) * Complex.I).im ≠ 0 := fun E' η' hη' => by
    simpa using hη'.ne'
  have hlim1 : Tendsto (fun n : ℕ => (((a + (tn n : ℝ) * (b - a) : ℝ) : ℂ) + ((((un n : ℚ) : ℝ) * η₀ : ℝ) : ℂ) *
      Complex.I)) atTop (𝓝 (((a + t * (b - a) : ℝ) : ℂ) + ((u * η₀ : ℝ) : ℂ) * Complex.I)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp ((hT.mul_const _).const_add _)).add
      (((Complex.continuous_ofReal.tendsto _).comp (hU.mul_const _)).mul_const _)
  have hlim2 : Tendsto (fun n : ℕ => (((a + (tn n : ℝ) * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I)) atTop
      (𝓝 (((a + t * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp ((hT.mul_const _).const_add _)).add tendsto_const_nhds
  have hF : Tendsto (fun n => F (((a + (tn n : ℝ) * (b - a) : ℝ) : ℂ) + ((((un n : ℚ) : ℝ) * η₀ : ℝ) : ℂ) * Complex.I)
      (((a + (tn n : ℝ) * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I)) atTop
      (𝓝 (F (((a + t * (b - a) : ℝ) : ℂ) + ((u * η₀ : ℝ) : ℂ) * Complex.I)
        (((a + t * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I))) := by
    refine (QD.Lib.BranchRegularity.continuous_matOpNorm.tendsto _).comp
      (((continuousAt_resBlk g (hz _ _ (mul_pos hu0 hη₀)) x y).tendsto.comp hlim1).sub
        ((continuousAt_resBlk g (hz _ _ hη₀) x y).tendsto.comp hlim2))
  rw [hηu]
  push_cast at hF ⊢
  refine le_of_tendsto hF (Eventually.of_forall fun n => ?_)
  have k := hB x hx y hy (tn n) (un n) (htn0 n) (htn1 n) (hun0 n) (hun1 n)
  push_cast at k
  exact k

/-- **(15.2) for the boundary blocks**: `‖B_{xy}(E) - G_{xy}(E + iη₀)‖ ≤ δ`. -/
lemma boundaryBlock_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {a b η₀ δ : ℝ} {S : Finset Site} (hab : a ≤ b)
    (hη₀ : 0 < η₀) (hB : BoundaryOk a b η₀ δ S h) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) {E : ℝ}
    (hE : E ∈ Set.Icc a b) {Bl : Matrix (Fin M) (Fin M) ℂ} (hBl : IsBoundaryBlock Φ E x y Bl) :
    matOpNorm (Bl - latticeResolventBlock Φ ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y) ≤ δ := by
  have hz : ∀ η : ℝ, 0 < η → ((E : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := fun η hη => by simpa using hη.ne'
  refine le_of_tendsto ((QD.Lib.BranchRegularity.continuous_matOpNorm.tendsto _).comp
    (hBl.sub tendsto_const_nhds)) ?_
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
  simp only [Function.comp_apply]
  rw [← resBlk_eq g hΦ (hz η hη.1), ← resBlk_eq g hΦ (hz η₀ hη₀)]
  exact boundaryOk_at g hab hη₀ hB hx hy hE ⟨hη.1, hη.2.le⟩

end QD.Rowslattice
