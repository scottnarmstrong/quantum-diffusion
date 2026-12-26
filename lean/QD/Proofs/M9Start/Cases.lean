module

public import QD.Proofs.M9Start.Tools
public import QD.Lib.OrbProfileTools
public import QD.Lib.LevelGrid
public import QD.Lib.GridDiameter
public import QD.Lib.GridSingleton
public import QD.Lib.BoxBounds

/-!
# The clauses of the initial estimate at one parameter

Paper: proof of Lemma 14.4. `slot_of_bounds` collects the clauses of Definition 13.1 from bounds valid for every
upper solution; `slot_of_level` derives these from the data of Lemma 14.3 at an earlier level `J` with `J^{b₃} ≤ L`. The two
grids of the lemma: a grid of level `ℓ_J`, and the singleton grid.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Start

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clauses at one parameter from bounds for every upper solution. -/
lemma slot_of_bounds {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ L : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {z : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hex : ∃ g : Λ → ℂ, IsUpperSolution H S (M8.startTime L) z g)
    (hall : ∀ g : Λ → ℂ, IsUpperSolution H S (M8.startTime L) z g →
      (∀ x, (matImPart (block (shiftedResolvent H S (M8.startTime L) z g) x x) -
          (((M8.radius L)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
        (((M8.radius L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
          matImPart (block (shiftedResolvent H S (M8.startTime L) z g) x x)).PosSemidef) ∧
      (∀ x y, matOpNorm (block (shiftedResolvent H S (M8.startTime L) z g) x y) ≤
        M8.radius L * profile Cpr qin L x.1 y.1) ∧
      distFromWalk S 𝒬 (M8.startTime L) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g)ᴴ) ≤
        ENNReal.ofReal μ₀ ∧
      distSame (1 - M8.startTime L) z.im
          (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g))
          (walkKernel S (M8.startTime L) (scStieltjes z) (scStieltjes z)) ≤ μ₀ ∧
      rmsDeviation Λobs g (scStieltjes z) ≤ μ₀ ∧
      ∀ i : Fin 3, displacementError (1 - M8.startTime L) z.im i
        (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g)ᴴ)
        (walkKernel S (M8.startTime L) (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 4) :
    Slot S 𝒬 Cpr qin μ₀ L Λobs z H := by
  obtain ⟨g, hg⟩ := hex
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall g hg
  exact ⟨g, hg, fun hn => ⟨⟨hn, h1, h2⟩, h3, h4, h5, h6⟩⟩

/-- The clauses at one parameter from the data of Lemma 14.3 at a level `J ≤ L^{1/b₃}`, taken at the time `s_L`. -/
lemma slot_of_level {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ ε L J : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {z : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hCpr : 0 < Cpr) (hqin : 0 < qin) (hε : ε ≤ μ₀) (hε4 : ε ≤ 1 / 4)
    (hJ : 1 ≤ J) (hJL : J ^ (40 : ℝ) ≤ L / 2) (hL : 2 ≤ L) (hJR : J ≤ M8.radius L) (hJ25 : J ^ (25 : ℝ) ≤ M8.radius L)
    (hη0 : 0 ≤ z.im) (hη : z.im ≤ 2 * L ^ (-10 : ℝ)) (hsub : Λobs ⊆ Λ)
    (hbox : IsBoxWithSidesAtLeast (2 * J + 2) Λobs)
    (hex : ∃ g : Λ → ℂ, IsUpperSolution H S (M8.startTime L) z g)
    (hall : ∀ g : Λ → ℂ, IsUpperSolution H S (M8.startTime L) z g →
      distFromWalk S 𝒬 (M8.startTime L) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g)ᴴ) ≤
        ENNReal.ofReal ε ∧
      distSame (1 - M8.startTime L) z.im
          (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g))
          (walkKernel S (M8.startTime L) (scStieltjes z) (scStieltjes z)) ≤ ε ∧
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (2 * J + 2) Q → rmsDeviation Q g (scStieltjes z) ≤ ε) ∧
      (∀ x, (matImPart (block (shiftedResolvent H S (M8.startTime L) z g) x x) -
          ((J⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
        ((J : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
          matImPart (block (shiftedResolvent H S (M8.startTime L) z g) x x)).PosSemidef) ∧
      (J ^ (40 : ℝ) ≤ heightLength (1 - M8.startTime L) z.im →
        (∀ k : Fin 3, displacementError (1 - M8.startTime L) z.im k
            (twoRes (shiftedResolvent H S (M8.startTime L) z g) (shiftedResolvent H S (M8.startTime L) z g)ᴴ)
            (walkKernel S (M8.startTime L) (scStieltjes z) (scStieltjes (conj z))) ≤ ε) ∧
        ∀ x y, matOpNorm (block (shiftedResolvent H S (M8.startTime L) z g) x y) ≤
          J ^ (25 : ℝ) * profile Cpr qin (heightLength (1 - M8.startTime L) z.im) x.1 y.1)) :
    Slot S 𝒬 Cpr qin μ₀ L Λobs z H := by
  obtain ⟨hh1, hh2⟩ := height_bounds hL hη0 hη
  have hJ0 : 0 < J := by linarith
  have hh0 : 0 < heightLength (1 - M8.startTime L) z.im := lt_of_lt_of_le (by linarith) hh1
  have hR0 : 0 ≤ M8.radius L := by linarith
  refine slot_of_bounds hex fun g hg => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall g hg
  obtain ⟨h6, h7⟩ := h5 (hJL.trans hh1)
  refine ⟨fun x => ?_, fun x y => ?_, h1.trans (ENNReal.ofReal_le_ofReal hε), h2.trans hε,
    (h3 Λobs hsub hbox).trans hε, fun i => (h6 i).trans hε4⟩
  · have hinv : (M8.radius L)⁻¹ ≤ J⁻¹ := inv_anti₀ hJ0 hJR
    have hnn : ∀ t : ℝ, 0 ≤ t → (((t : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun t ht =>
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 ht)
    obtain ⟨h8, h9⟩ := h4 x
    constructor
    · have h := h8.add (hnn _ (sub_nonneg.2 hinv))
      refine (congrArg Matrix.PosSemidef ?_).mp h
      push_cast
      module
    · have h := h9.add (hnn _ (sub_nonneg.2 hJR))
      refine (congrArg Matrix.PosSemidef ?_).mp h
      push_cast
      module
  · have hp : 0 ≤ profile Cpr qin (heightLength (1 - M8.startTime L) z.im) x.1 y.1 := by
      unfold profile
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg
        (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCpr.le hqin.le) hh0.le))) _)
    exact (h7 x y).trans (mul_le_mul hJ25
      (QD.Lib.OrbProfileTools.profile_mono_length hCpr hqin hh0 hh2 x.1 y.1) hp hR0)

/-- A grid of level `ℓ` on a cube of side at least `ℓ`: its cells are boxes of diameter at most `3ℓ`. -/
lemma exists_grid {Λ : Finset (Fin 3 → ℤ)} {n ℓ : ℕ} (hΛ : IsCubeOfSide Λ n) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) :
    ∃ 𝒢 : Finpartition Λ, IsGridOfLevel ℓ Λ 𝒢 ∧
      ∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, supDist x y ≤ 3 * ℓ := by
  obtain ⟨a, rfl⟩ := hΛ
  obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel a hℓ hn
  refine ⟨𝒢, h𝒢, fun Q hQ => ⟨?_, fun x hx y hy => ?_⟩⟩
  · obtain ⟨_, _, -, P, hP, hparts⟩ := h𝒢
    rw [hparts, Finset.mem_image] at hQ
    obtain ⟨I, hI, rfl⟩ := hQ
    rw [Fintype.mem_piFinset] at hI
    have hu : ∀ i, ∃ u v : ℤ, u ≤ v ∧ I i = Finset.Icc u v := by
      intro i
      obtain ⟨⟨u, v, huv⟩, -⟩ := hP i (I i) (hI i)
      refine ⟨u, v, ?_, huv⟩
      have h := (P i).nonempty_of_mem_parts (hI i)
      rw [huv, Finset.nonempty_Icc] at h
      exact h
    choose u v huv hIuv using hu
    refine ⟨u, v, huv, ?_⟩
    unfold box
    rw [Pi.Icc_eq]
    exact congrArg Fintype.piFinset (funext hIuv)
  · have h1 : supDist x y ≤ M3.gridDiameter 𝒢 := by
      unfold M3.gridDiameter
      refine le_trans ?_ (Finset.le_sup hQ)
      refine le_trans ?_ (Finset.le_sup hx)
      exact Finset.le_sup (f := fun y => supDist x y) hy
    exact h1.trans (QD.Lib.GridDiameter.gridDiameter_le h𝒢)

/-- The cells of the singleton grid are boxes of diameter `0`. -/
lemma singletonGrid_cells (Q : Finset (Fin 3 → ℤ)) (hQ : Q ∈ (M6.singletonGrid Λ).parts) :
    IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, supDist x y = 0 := by
  unfold M6.singletonGrid at hQ
  obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 hQ
  refine ⟨⟨a, a, le_rfl, ?_⟩, fun x hx y hy => ?_⟩
  · unfold box
    rw [Finset.Icc_self]
  · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact QD.Lib.Walk.supDist_self a

end QD.M9Start
