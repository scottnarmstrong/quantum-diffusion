module

public import QD.Proofs.Count.Arith
public import QD.Lib.CubeLaw
public import QD.Proofs.Count.Candidate
public import QD.Statements.M8.Count
public import QD.Statements.M8.M8Corner
public import QD.Lib.UnionBound

/-!
# Proof of Proposition 13.3 (spectral count at prescribed sites)

 .

* Step 1. Lemma 13.14 with `D + 1` gives a large principal minor of `Im G` on `m = 100 (k_* + 1)⁴ M` coordinates of
  the corner cube. The union `Ω_*` of the cubes of side `w₀` along lattice paths to the sites of these coordinates carries
  vertex-disjoint paths (Proposition 9.4): `QD.Count.hasDisjointPaths_region`.
* Steps 2-4, for one set of coordinates: `QD.Count.candidate`.
* The union bound over the sets of coordinates and the sizes for large `Θ` (`QD.Count.exists_large`) are below.

The frame of Proposition 9.9 is chosen measurably from the exterior of the block (`QD.Lib.MeasurableFrame`), so the leading
eigenframe and the selected rows need no measurable selection.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Count

open QD.Lib.PathRegion QD.Lib.PrincipalMinors QD.Lib.RegionPaths QD.Lib.UnionBound

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The law of `H^Λ_1` bounds the probabilities of its preimages. -/
lemma measure_preimage_le (c : Cond) (hc0 : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) (T : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) :
    P ((fun ω => hermitianBM (walkMatrix c Λ) W 1 ω) ⁻¹' T) ≤
      gaussMatLaw (fun p q : Λ × Fin M => √(walkMatrix c Λ p.1 q.1 / M)) T := by
  obtain ⟨hm, hmap⟩ := QD.Lib.CubeLaw.map_hermitianBM hW (walkMatrix c Λ)
    (fun x y => QD.Lib.Walk.walkMatrix_symm x y) (fun x y hxy h => QD.Lib.CubeLaw.walk_far c hc0 hdeg hxy h) 1
  simp only [NNReal.coe_one, one_mul] at hmap
  rw [← hmap]
  exact Measure.le_map_apply hm.aemeasurable T

/-- The numerical inequalities behind the two union bounds, for `A = M (C X)`, `B = M (κ log + C X)`, `N = m log(..)`. -/
lemma total_le {y A B N Θ D : ℝ} (hA : A ≤ y / 32) (hB : B ≤ y / 32) (hN : N ≤ y / 32) (hy : 16 * (D + 2) * Θ ≤ y)
    (hΘ : 2 ≤ Θ) (hD : 0 ≤ D) :
    Real.exp N * (2 * Real.exp (A - y / 8) + Real.exp (B - y / 4)) ≤ Real.exp (-((D + 1) * Θ)) := by
  have hy0 : 0 ≤ y := le_trans (mul_nonneg (by linarith) (by linarith)) hy
  have h1 : Real.exp (A - y / 8) ≤ Real.exp (-(3 * y / 32)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (B - y / 4) ≤ Real.exp (-(3 * y / 32)) := Real.exp_le_exp.2 (by linarith)
  have h3 : (3 : ℝ) ≤ Real.exp Θ := by
    have := Real.add_one_le_exp Θ
    linarith
  calc Real.exp N * (2 * Real.exp (A - y / 8) + Real.exp (B - y / 4))
      ≤ Real.exp (y / 32) * (3 * Real.exp (-(3 * y / 32))) :=
        mul_le_mul (Real.exp_le_exp.2 hN) (by linarith)
          (add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = 3 * Real.exp (-(y / 16)) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp Θ * Real.exp (-((D + 2) * Θ)) :=
        mul_le_mul h3 (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-((D + 1) * Θ)) := by
        rw [← Real.exp_add]
        ring_nf

/-- Twice `e^{-(D+1)Θ}` is at most `e^{-DΘ}`. -/
lemma two_exp_le {Θ D : ℝ} (hΘ : 2 ≤ Θ) :
    Real.exp (-((D + 1) * Θ)) + Real.exp (-((D + 1) * Θ)) ≤ Real.exp (-(D * Θ)) := by
  have h2 : (2 : ℝ) ≤ Real.exp Θ := by
    have := Real.add_one_le_exp Θ
    linarith
  have e : Real.exp (-(D * Θ)) = Real.exp Θ * Real.exp (-((D + 1) * Θ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e, ← two_mul]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)

/-- **Proposition 13.3**. -/
theorem proof : QD.M8Corner.Stmt → QD.M5Minors.Stmt → QD.M5Prescribed.Stmt → QD.Paths.Stmt → QD.Products.Stmt →
    QD.M5PositiveClaim.Stmt → QD.CauchyInterlacing.Stmt → QD.ExteriorPowerFormula.Stmt → QD.Count.Stmt := by
  intro hCorner hMinors hPresc hP hProd hPos hI hE cstar hcs hcs' a b ha hab hb ctr Ctr hctr hCtr
  obtain ⟨cdens₀, h0, hC⟩ := hCorner cstar hcs hcs' a b ha hab hb ctr Ctr hctr hCtr
  refine ⟨cdens₀, h0, fun cdens h1 h2 cloc hcloc Cη hCη kStar hk νstar D hν hD w₀ hw₀ => ?_⟩
  obtain ⟨M1, Θ1, hcor⟩ := hC cdens h1 h2 cloc hcloc Cη hCη (D + 1) (by linarith)
  have hcs1 : cstar ≤ 1 := hcs'.trans (by norm_num)
  set cdet : ℝ := νstar / (20 * ((kStar : ℝ) + 1) + 20) with hcdet
  have hcdet0 : 0 < cdet := div_pos hν (by positivity)
  have hcν : (10 * ((kStar : ℝ) + 1) + 5) * cdet < νstar := by
    have e : cdet * (20 * ((kStar : ℝ) + 1) + 20) = νstar := by
      rw [hcdet]
      exact div_mul_cancel₀ _ (by positivity)
    have h3 : (0 : ℝ) ≤ kStar := Nat.cast_nonneg _
    nlinarith only [e, h3, hcdet0]
  set Cm := momConst hcs hcs1 hMinors with hCm
  set Cp := prescConst hcs hcs1 hPresc with hCp
  have hCm0 : 0 ≤ Cm := (momConst_pos hcs hcs1 hMinors).le
  have hCp0 : 0 ≤ Cp := (prescConst_pos hcs hcs1 hPresc).le
  obtain ⟨Θ2, hlarge⟩ := exists_large kStar w₀ (C := max Cm Cp) (c := cdet / 32) (le_max_of_le_left hCm0)
    (div_pos hcdet0 (by norm_num))
  refine ⟨max M1 (max 1 (max (momStart hcs hcs1 hMinors : ℝ) (max (prescStart hcs hcs1 hPresc : ℝ)
    (16 * (D + 2) / cdet)))), max Θ1 Θ2, ?_⟩
  intro M hM Θ hΘ η hη E hEab n Λ hΛcube corner ε hε hsub c hc hdeg Ω mΩ P ℱ W hW S H G Λ' k ncell cell IsCellIdx
    hgood 𝒜 h𝒜
  simp only [max_le_iff] at hM hΘ
  obtain ⟨hM1, hMone, hMm, hMp, hMD⟩ := hM
  have hMn : 1 ≤ M := by exact_mod_cast hMone
  have hMmn : momStart hcs hcs1 hMinors ≤ M := by exact_mod_cast hMm
  have hMpn : prescStart hcs hcs1 hPresc ≤ M := by exact_mod_cast hMp
  have hL := hlarge Θ hΘ.2
  have hΘ2 := hL.two_le
  have hΘ0 : 0 < Θ := by linarith
  set L := cornerSide Θ with hLdef
  obtain ⟨hmbound, hsize⟩ := hL.sizes M hMn hη.1
  set m := 100 * (kStar + 1) ^ 4 * M with hm
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 4)) hMn
  -- `z = E + iη`
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hη0 : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hη.2.1
  have hη1 : η ≤ 1 := hη.2.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hzim : 0 < z.im := by simpa [hz] using hη0
  have hzn : ‖z‖ ≤ 3 := by
    have h3 : |E| ≤ 2 := abs_le.2 ⟨by linarith [hEab.1], by linarith [hEab.2]⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hη0]
    linarith
  -- the region `Λ'₀` lies in `Λ`
  have hΛ : ∀ t ∈ Fintype.piFinset fun _ => Finset.range L, siteAt corner ε t ∈ Λ := by
    intro t ht
    refine hsub ?_
    rw [QD.M8.countCube, orientedBox_zero]
    refine Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_)
    exact Finset.range_subset_range.2 hL.side_le (Fintype.mem_piFinset.1 ht i)
  set sd : Λ × Fin M → Λ × Fin M → ℝ := fun p q => √(walkMatrix c Λ p.1 q.1 / M) with hsd
  have hlaw : M5.IsBlockGaussianLaw (nnGraph Λ) cstar 1 M (gaussMatLaw sd) := by
    have h := QD.Lib.CubeLaw.isBlockGaussianLaw_time (Λ := Λ) (M := M) (θ := 1) (s := 1) hcs.le
      (hcs'.trans (by norm_num)) zero_le_one le_rfl le_rfl c hc hdeg
    simpa only [one_mul] using h
  set J : Finset (Λ × Fin M) := orbitalsOf M (Finset.univ.filter fun x : Λ => x.1 ∈ QD.M8.cornerSubcube corner ε Θ)
    with hJ
  have hJmem : ∀ p : Λ × Fin M, p ∈ J ↔ p.1.1 ∈ QD.M8.cornerSubcube corner ε Θ := fun p => by
    rw [hJ, mem_orbitalsOf, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  set t := Real.exp (-(Θ ^ (0.98 : ℝ))) with ht
  set δ := t ^ m * ((J.card.choose m : ℕ) : ℝ)⁻¹ with hδ
  -- the sizes
  have hJcard : J.card ≤ M * L ^ 3 := by
    have h3 : (Finset.univ.filter fun x : Λ => x.1 ∈ QD.M8.cornerSubcube corner ε Θ).card ≤ L ^ 3 := by
      have h4 : (QD.M8.cornerSubcube corner ε Θ).card ≤ L ^ 3 := by
        rw [cornerSubcube_eq, orientedBox_zero]
        refine Finset.card_image_le.trans_eq ?_
        simp [hLdef]
      refine le_trans (Finset.card_le_card_of_injOn (fun x : Λ => x.1) (fun x hx => ?_)
        Subtype.val_injective.injOn) h4
      exact (Finset.mem_filter.1 hx).2
    rw [hJ, orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm M]
    exact Nat.mul_le_mul_right _ h3
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hMn
  have hLR : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := le_trans (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 4)) hL.side_k
    exact_mod_cast this
  set X : ℝ := (w₀ : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * L)) with hX
  set lg := Real.log (M * (L : ℝ) ^ 3) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hMR (one_le_pow₀ hLR))
  set R := Θ ^ (0.98 : ℝ) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hΘ0.le _
  have hκ1 : (1 : ℝ) ≤ (kStar : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlk0 : 0 ≤ ((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) := by
    refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hκ1)) hMR
  have hX0 : 0 ≤ X := by positivity
  have hsize' : 100 * ((kStar : ℝ) + 1) ^ 4 * (lg + R) +
      ((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) + max Cm Cp * X ≤ cdet / 32 * Θ := hsize
  have hmain0 : 0 ≤ 100 * ((kStar : ℝ) + 1) ^ 4 * (lg + R) :=
    mul_nonneg (by positivity) (add_nonneg hlg0 hR0)
  set y := cdet * M * Θ with hy
  have hmR : (m : ℝ) = 100 * ((kStar : ℝ) + 1) ^ 4 * M := by
    rw [hm]
    push_cast
    ring
  have hMsize : ∀ u : ℝ, u ≤ cdet / 32 * Θ → (M : ℝ) * u ≤ y / 32 := fun u hu => by
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq ?_
    rw [hy]
    ring
  have hA : (M : ℝ) * (Cm * X) ≤ y / 32 := by
    refine hMsize _ ?_
    have := mul_le_mul_of_nonneg_right (le_max_left Cm Cp) hX0
    linarith
  have hB : (M : ℝ) * (((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) + Cp * X) ≤ y / 32 := by
    refine hMsize _ ?_
    have := mul_le_mul_of_nonneg_right (le_max_right Cm Cp) hX0
    linarith
  have hN : (m : ℝ) * (lg + R) ≤ y / 32 := by
    have e : (m : ℝ) * (lg + R) = M * (100 * ((kStar : ℝ) + 1) ^ 4 * (lg + R)) := by
      rw [hmR]
      ring
    rw [e]
    refine hMsize _ ?_
    have := mul_nonneg (hCm0.trans (le_max_left Cm Cp)) hX0
    linarith
  have hyD : 16 * (D + 2) * Θ ≤ y := by
    rw [div_le_iff₀ hcdet0] at hMD
    have := mul_le_mul_of_nonneg_right hMD hΘ0.le
    rw [hy]
    linarith
  have hJpow : (J.card : ℝ) ^ m ≤ Real.exp ((m : ℝ) * lg) := by
    have h3 : (J.card : ℝ) ≤ M * (L : ℝ) ^ 3 := by exact_mod_cast hJcard
    have h4 : (0 : ℝ) < M * (L : ℝ) ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
    rw [Real.exp_nat_mul, hlg, Real.exp_log h4]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
  -- one candidate set of coordinates
  have hcand : ∀ E' ∈ J.powersetCard m, m ≤ J.card →
      ∃ Bad : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        gaussMatLaw sd Bad ≤ ENNReal.ofReal
          (2 * Real.exp (M * (Cm * X) - y / 8) + Real.exp
            (M * (((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) + Cp * X) - y / 4)) ∧
        ∀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₁.IsHermitian → H₁ ∉ Bad →
          δ ≤ (principalMinor (matImPart (matResolvent H₁ z)) E').re →
            CountHolds 𝒜 kStar (Real.exp (-(νstar * Θ))) (matImPart (matResolvent H₁ z)) := by
    intro E' hE' hmJ
    obtain ⟨hE'J, hE'card⟩ := Finset.mem_powersetCard.1 hE'
    have hbox : ∀ p ∈ E', p.1.1 ∈ QD.M8.orientedBox corner ε 0 L := fun p hp => (hJmem p).1 (hE'J hp)
    have hw : kStar + 2 ≤ w₀ := le_of_lt (lt_of_le_of_lt (by nlinarith only) hw₀)
    have hδlow : Real.exp y ^ 3 * Real.exp (-(10 * cdet * Θ)) ^ (50 * (kStar + 1) ^ 4 * M + 1) < δ := by
      have h3 : Real.exp (-((m : ℝ) * (lg + R))) ≤ δ := by
        have h4 : (0 : ℝ) < ((J.card.choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hmJ
        have h5 : ((J.card.choose m : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * lg) :=
          le_trans (by exact_mod_cast Nat.choose_le_pow J.card m) hJpow
        have e : Real.exp (-((m : ℝ) * (lg + R))) = t ^ m * (Real.exp ((m : ℝ) * lg))⁻¹ := by
          rw [ht, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
          ring_nf
        rw [e, hδ]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ h4 h5) (pow_nonneg (Real.exp_nonneg _) _)
      refine lt_of_lt_of_le ?_ h3
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_lt_exp.2 ?_
      have h6 : (M : ℝ) ≤ ((50 * (kStar + 1) ^ 4 * M : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left M (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 4))
      have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos hcdet0 hΘ0).le
      have h8 : 0 < cdet * Θ := mul_pos hcdet0 hΘ0
      have h9 : cdet * Θ ≤ y := by
        rw [hy]
        nlinarith only [h8, hMR]
      push_cast at h7 ⊢
      rw [hy] at hN h9 ⊢
      linarith
    exact candidate hMinors hPresc hI hE hP hProd hPos hMn hk hε hw hL.side_w hΛ h𝒜 hcs hcs1 hMmn hMpn sd hlaw hzim
      hzn hcdet0 hΘ0 hcν E' hE'card hbox hδlow
  -- the union of the exceptional sets
  have hex : ∀ E' : Finset (Λ × Fin M), ∃ Bad : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      E' ∈ J.powersetCard m → m ≤ J.card → gaussMatLaw sd Bad ≤ ENNReal.ofReal
          (2 * Real.exp (M * (Cm * X) - y / 8) + Real.exp
            (M * (((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) + Cp * X) - y / 4)) ∧
        ∀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₁.IsHermitian → H₁ ∉ Bad →
          δ ≤ (principalMinor (matImPart (matResolvent H₁ z)) E').re →
            CountHolds 𝒜 kStar (Real.exp (-(νstar * Θ))) (matImPart (matResolvent H₁ z)) := by
    intro E'
    by_cases h : E' ∈ J.powersetCard m ∧ m ≤ J.card
    · obtain ⟨Bad, hBad⟩ := hcand E' h.1 h.2
      exact ⟨Bad, fun _ _ => hBad⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Bad hBad using hex
  have hmJ_of : ∀ E' ∈ J.powersetCard m, m ≤ J.card := fun E' hE' => by
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 hE'
    exact h4 ▸ Finset.card_le_card h3
  have hUnion : gaussMatLaw sd (⋃ E' ∈ J.powersetCard m, Bad E') ≤ ENNReal.ofReal (Real.exp (-((D + 1) * Θ))) := by
    refine (measure_biUnion_powersetCard_le _ J m Bad fun E' hE' => (hBad E' hE' (hmJ_of E' hE')).1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_right hJpow (add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (Real.exp_nonneg _))).trans (total_le hA hB ?_ hyD hΘ2 hD.le)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hR0
    linarith
  -- the corner lemma and the conclusion
  have hcorner := hcor M hM1 Θ hΘ.1 η hη E hEab n Λ hΛcube corner ε hε hsub c hc hdeg Ω mΩ P ℱ W hW hgood m hm1
    hmbound
  refine le_trans (measure_mono (t := {ω | QD.M8.StartEstimate ctr Ctr Θ E η Λ' (H ω) ∧
      ¬ ∃ V : Matrix (Λ × Fin M) (Fin m) ℂ, orbProjSet M (QD.M8.cornerSubcube corner ε Θ) * V = V ∧ Vᴴ * V = 1 ∧
        Matrix.PosSemidef (Vᴴ * matImPart (G ω) * V - ((t : ℝ) : ℂ) • 1)} ∪
      H ⁻¹' (⋃ E' ∈ J.powersetCard m, Bad E')) ?_) ?_
  swap
  · refine (measure_union_le _ _).trans ((add_le_add hcorner
      ((measure_preimage_le c (fun x j => hcs.le.trans (hc x j)) hdeg hW _).trans hUnion)).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (two_exp_le hΘ2)
  intro ω ⟨hstart, hnot⟩
  by_cases hV : ∃ V : Matrix (Λ × Fin M) (Fin m) ℂ, orbProjSet M (QD.M8.cornerSubcube corner ε Θ) * V = V ∧
      Vᴴ * V = 1 ∧ Matrix.PosSemidef (Vᴴ * matImPart (G ω) * V - ((t : ℝ) : ℂ) • 1)
  swap
  · exact Or.inl ⟨hstart, hV⟩
  refine Or.inr ?_
  obtain ⟨V, hVQ, hVV, hVpos⟩ := hV
  have hH : (H ω).IsHermitian := QD.Lib.M6Path.isHermitian_input S _
  set A := matImPart (G ω) with hAdef
  have hApos : A.PosSemidef := by
    have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hzim).1
    change (matImPart (matResolvent (H ω) z)).PosSemidef
    unfold matResolvent
    rw [h]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hzim.le)
  have hV0 : ∀ p i, p ∉ J → V p i = 0 := fun p i hp => by
    have h := congrFun (congrFun hVQ p) i
    rw [orbProjSet, Matrix.diagonal_mul, ite_eq_right (mt (hJmem p).2 hp), zero_mul] at h
    exact h.symm
  obtain ⟨hr1, hr2⟩ := restrict_isometry A J V hV0
  obtain ⟨E₁, hE₁card, hE₁⟩ := exists_large_principalMinor hI hE (hApos.submatrix (Subtype.val : J → Λ × Fin M))
    hm1 (V.submatrix (Subtype.val : J → Λ × Fin M) id) (hr1.trans hVV) (Real.exp_nonneg _)
    (by
      change Matrix.PosSemidef ((V.submatrix (Subtype.val : J → Λ × Fin M) id)ᴴ * compress A J *
        V.submatrix Subtype.val id - ((t : ℝ) : ℂ) • 1)
      rw [hr2]
      exact hVpos)
  set E' := E₁.map (Function.Embedding.subtype fun p => p ∈ J) with hE'
  have hE'mem : E' ∈ J.powersetCard m := by
    refine Finset.mem_powersetCard.2 ⟨fun p hp => ?_, by rw [hE', Finset.card_map, hE₁card]⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
    exact q.2
  have hδE : δ ≤ (principalMinor A E').re := by
    rw [hE', ← principalMinor_compress, hδ, ← Fintype.card_coe J]
    exact hE₁
  refine Set.mem_iUnion₂.2 ⟨E', hE'mem, ?_⟩
  by_contra hcon
  exact hnot ((hBad E' hE'mem (hmJ_of E' hE'mem)).2 (H ω) hH hcon hδE)

end QD.Count
