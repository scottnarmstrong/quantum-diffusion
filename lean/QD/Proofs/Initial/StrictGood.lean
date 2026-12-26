module

public import QD.Proofs.Initial.StrictLive
public import QD.Defs.M6.Stopping
public import QD.Proofs.Initial.PathClauses

/-!
# Proposition 10.3: the strict bounds at every live time, along one path (proof of Proposition 10.3)

"By (10.23), (10.24), (10.32) and the real comparison following it, all the bounds defining the stopping
time are strict." Along one path `u ↦ H_u` with trace field `gp`, given the conclusions of the probabilistic inputs on the run
(`M6TraceClaim`, Lemma 10.6, `M6DistanceClaim`, Lemma 10.9, Lemma 10.10, Lemma 10.11, Step 3), the reference bounds and the
numerical conditions on `M`, every bound of `M6.StoppingBounds` is strict at every live time (`StrictBounds`).
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- At `η = 0` the transform of the stopping bounds is the real transform. -/
lemma pairT_eq_realT {E η : ℝ} (hη : η = 0) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (g : Λ → ℂ) :
    pairT 𝒬 s (⟨E, η⟩ : ℂ) (conj (⟨E, η⟩ : ℂ)) (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
      (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) g (fun x => conj (g x)) = realT 𝒬 s E g := by
  subst hη
  have hz : (⟨E, 0⟩ : ℂ) = (E : ℂ) := Complex.ext rfl rfl
  rw [ite_eq_right_iff.2 (fun h => absurd h (lt_irrefl 0)), hz, Complex.conj_ofReal]
  rfl

/-- The run up to `s` (`Live`) for one path. -/
def PathLive (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop b A : ℝ) (n : ℕ) (E η : ℝ) (z m : ℂ)
    (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0) : Prop :=
  ∀ u : ℝ≥0, u ≤ s →
    (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) η ≤ min ((M : ℝ) ^ b) (A * n) ∧
    (if 0 < η then IsUpperSolution (Hp u) S u z (gp u) else IsPositiveBranch (Hp u) S u E (gp u)) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u)

lemma PathLive.mono {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {z m : ℂ}
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} {s u : ℝ≥0}
    (h : PathLive S Cpr q CH Cpos Cmom Cop b A n E η z m Hp gp s) (hu : u ≤ s) :
    PathLive S Cpr q CH Cpos Cmom Cop b A n E η z m Hp gp u :=
  fun v hv => h v (hv.trans hu)

lemma PathLive.base_pos {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {z m : ℂ}
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} {s : ℝ≥0} (hη : 0 ≤ η)
    (h : PathLive S Cpr q CH Cpos Cmom Cop b A n E η z m Hp gp s) : 0 < 1 - (s : ℝ) + η := by
  obtain ⟨h1, h2, -⟩ := h s le_rfl
  rcases hη.lt_or_eq with hη' | hη'
  · linarith
  · have := h2 hη'.symm
    linarith

/-- **Item 3: the strict bounds at every live time** along one path, from the conclusions of the inputs. -/
theorem strict_of_good (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSsym : ∀ w v, S w v = S v w) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1)
    (hMono : QD.M6MonotoneClaim.Stmt) (hProf : QD.M6Profiles.Stmt)
    {Cpr q CH Cpos Cmom Cop b A Cref C Cc ε a CqT CqR CqD : ℝ} {n : ℕ} {E η : ℝ} (hM : 0 < M)
    (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hCpos : 0 ≤ Cpos) (hCmom : 0 < Cmom) (hCop : 0 < Cop)
    (hCref : 0 ≤ Cref) (hC : 0 ≤ C) (hCc : 0 ≤ Cc) (hε : 0 ≤ ε) (ha1 : 1 ≤ a)
    (hm0 : (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ≠ 0)
    (hPsum : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ^ 2 ≤ C * h)
    (hPconv : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x y, ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤
      Cc * min h (h ^ 2 * M6.sqProfile Cpr q h x y))
    (hPfar : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x y, Cpr * q ^ 2 * h ≤ supDist x y →
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤ C * h ^ 2 * M6.sqProfile Cpr q h x y)
    (hRef : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 < 1 - u + η → heightLength (1 - u) η ≤ A * n →
      IsUnit (walkLambda (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S) ∧
        ∀ a b : Λ, ‖walkKernel S u (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) a b‖ ≤
            Cref * M6.sqProfile Cpr q (heightLength (1 - u) η) a.1 b.1)
    (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ)
    (hstart : shiftedResolvent (Hp 0) S (0 : ℝ≥0) ⟨E, η⟩ (gp 0) =
      (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    (hHam : ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → matOpNorm (Hp s) < CH)
    (hT : ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      ∀ x, ‖gp s x - (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)‖ ≤ CqT * (M : ℝ) ^ (-0.52 : ℝ))
    (hR : ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      (∀ x y, ‖(twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) -
          walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
            (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) x y‖ ≤
        CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
      ∀ x y,
        IntervalIntegrable (fun u : ℝ =>
          (twoRes (shiftedResolvent (Hp u.toNNReal) S u.toNNReal ⟨E, η⟩ (gp u.toNNReal))
            (shiftedResolvent (Hp u.toNNReal) S u.toNNReal ⟨E, η⟩ (gp u.toNNReal))ᴴ * cplx S *
           twoRes (shiftedResolvent (Hp u.toNNReal) S u.toNNReal ⟨E, η⟩ (gp u.toNNReal))
            (shiftedResolvent (Hp u.toNNReal) S u.toNNReal ⟨E, η⟩ (gp u.toNNReal))ᴴ) x y) volume 0 s ∧
        ‖(twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ -
            twoRes (shiftedResolvent (Hp 0) S (0 : ℝ≥0) ⟨E, η⟩ (gp 0))
              (shiftedResolvent (Hp 0) S (0 : ℝ≥0) ⟨E, η⟩ (gp 0))ᴴ) x y -
          timeIntegral (fun u => (twoRes (shiftedResolvent (Hp u) S u ⟨E, η⟩ (gp u))
            (shiftedResolvent (Hp u) S u ⟨E, η⟩ (gp u))ᴴ * cplx S *
            twoRes (shiftedResolvent (Hp u) S u ⟨E, η⟩ (gp u)) (shiftedResolvent (Hp u) S u ⟨E, η⟩ (gp u))ᴴ) x y) 0 s‖ ≤
        CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1)
    (hD : ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj ⟨E, η⟩)
          (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) (gp s) (fun x => conj (gp s x))
          (twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ) ≤
        ENNReal.ofReal (CqD * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)) ∧
      (η = 0 → relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E (gp s))
          (twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ) ≤
        ENNReal.ofReal (CqD * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M))))
    (hMom : ∀ x y : Λ, ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      M6.blockMoment (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) x y ≤
        Cmom / 2 * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1)
    (hPole : ∀ x y : Λ, ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s → ∀ lam : ℝ,
      M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (heightLength (1 - s) η)
        (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) x y) lam → lam ≤ 3 * Cop / 4)
    (hRows : ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s → ∀ x y : Λ,
      let Z := twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ -
        walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E))
      √(∑ w, ‖Z x w‖ ^ 2) + √(∑ w, ‖Z w y‖ ^ 2) ≤ ε * √(heightLength (1 - s) η))
    (hnT : CqT * (M : ℝ) ^ (-0.52 : ℝ) < (M : ℝ) ^ (-0.49 : ℝ))
    (hnR : CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) < (M : ℝ) ^ (-0.49 : ℝ))
    (hnD : CqD * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M) < (M : ℝ) ^ (-0.49 : ℝ))
    (hfarC : 4 * C * (2 * Real.exp (√2 / Cpr)) * Cpos ^ 2 / q + CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) < Cpos)
    (hnearC : Cref + (CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) + (1 + q) ^ q *
      (4 * ε * ((Cref + Cpos) * √C) * (a + 1) +
      (Cpos + Cref) ^ 2 * (2 * Real.exp (√2 / Cpr)) * Cc * (2 / q * (2 * Cpr * q / a) ^ q))) < Cpos) :
    ∀ s, PathLive S Cpr q CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s →
      StrictBounds S Cpr q CH Cpos Cmom Cop s η ⟨E, η⟩ (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) (Hp s)
        (gp s) := by
  intro s hL
  have hs := hL.base_pos hη
  have hq0 : 0 < q := by linarith
  unfold StrictBounds
  have hf : ∀ x y : Λ, 0 < M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1 := fun x y =>
    sqProfile_pos (by linarith) hq0 (heightLength_pos' hs) x.1 y.1
  have hM49 : (0 : ℝ) < (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hM) _
  obtain ⟨hs1, -, hsh, -, -⟩ := hL s le_rfl
  refine ⟨hHam s hs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hD s hL).1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hM49).2 hnD)
  · intro hη0
    rw [pairT_eq_realT hη0]
    exact ((hD s hL).2 hη0).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hM49).2 hnD)
  · exact fun x => (hT s hL x).trans_lt hnT
  · intro x y
    exact ((hR s hL).1 x y).trans_lt (mul_lt_mul_of_pos_right hnR (hf x y))
  · intro x y
    have hKs : ∀ u ∈ Icc 0 (s : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 0 < 1 - u + η ∧ heightLength (1 - u) η ≤ A * n := by
      intro u hu
      refine ⟨hu.1, hu.2.trans hs1, by linarith [hu.2], ?_⟩
      exact (QD.Lib.Moment.heightLength_mono hu.2 hs).trans (hsh.trans (min_le_right _ _))
    refine re_twoRes_lt S hS0 hS1 hSsym hSloc hMono hProf hM hm0 hCpr hq hη hη1 hCpos hCref hC hCc hε ha1
      hPsum hPconv hPfar Hp gp s hs (fun u hu => ?_) (fun u hu => ?_) (fun u hu a b => ?_) (fun u hu => ?_) x y
      ((hR s hL).2 x y).1 ((hR s hL).2 x y).2 hstart hfarC hnearC
    · obtain ⟨h0, h1, h2, h3⟩ := hKs u hu
      exact (hRef u h0 h1 h2 h3).1
    · obtain ⟨h0, h1, h2, h3⟩ := hKs u hu
      exact (hRef u h0 h1 h2 h3).2
    · exact (hL u hu).2.2.2.2.2.2.2.2.2.1 a b
    · exact hRows u (hL.mono hu)
  · intro x y
    have h2 : Cmom / 2 * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1 <
        Cmom * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1 :=
      mul_lt_mul_of_pos_right (by linarith) (hf x y)
    exact (hMom x y s hL).trans_lt h2
  · intro x y lam hlam
    have := hPole x y s hL lam hlam
    linarith

end QD.Initial
