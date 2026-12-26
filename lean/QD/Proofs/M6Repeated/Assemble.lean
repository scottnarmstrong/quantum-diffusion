module

public import QD.Lib.SiteFacts
public import QD.Proofs.M6Repeated.RunPath
public import QD.Proofs.M6Repeated.Clauses
public import QD.Proofs.M6Repeated.Count

/-!
# Lemma 10.6: the assembly for one choice of the data

`GoodAt`: both clauses of the lemma at the time `s` on one path. `goodAt_of`: from the forcing ((10.25), both second
resolvents) at every time up to `s`, the start `X_0 = m²` and the stopping bound (`repeated_clause`). `path_zero`: the start.
`setting_bound`: the forcing runs for `l = false, true` (`run_bound`) and the union bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Repeated
open QD.Lib.M8TailShared (twoRes_smul_one)

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Both clauses of the lemma at the time `s` on one path, with the bound `B`. -/
def GoodAt {Ω : Type*} (S : Matrix Λ Λ ℝ) (z m : ℂ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (gp : ℝ≥0 → Ω → Λ → ℂ)
    (B : Λ → Λ → ℝ) (s : ℝ≥0) (ω : Ω) : Prop :=
  (∀ x y, ‖(pathX S z W gp false s ω - walkKernel S s m m) x y‖ ≤ B x y) ∧
  ∀ sa ≤ s, ∀ cj : Bool, ∀ x y,
    IntervalIntegrable (fun u : ℝ => (pathX S z W gp cj u.toNNReal ω * cplx S * pathX S z W gp cj u.toNNReal ω) x y)
      volume sa s ∧
    ‖(pathX S z W gp cj s ω - pathX S z W gp cj sa ω) x y -
      timeIntegral (fun u => (pathX S z W gp cj u ω * cplx S * pathX S z W gp cj u ω) x y) sa s‖ ≤ B x y

/-- **Both clauses on one path.** -/
lemma goodAt_of {Ω : Type*} {S : Matrix Λ Λ ℝ} {z m : ℂ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {gp : ℝ≥0 → Ω → Λ → ℂ} {ω : Ω} {s : ℝ≥0} {η Cpr q b ε Cpw Cfin : ℝ}
    (hpw : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η → heightLength (1 - s) η ≤ (M : ℝ) ^ b →
      ∀ X : ℝ → Matrix Λ Λ ℂ, ContinuousOn X (Icc 0 s) → X 0 = m ^ 2 • 1 → ∀ ε : ℝ, 0 ≤ ε →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖X u x y - X 0 x y - ∫ v in (0 : ℝ)..u, (X v * cplx S * X v) x y‖ ≤
        ε * prof η Cpr q x y s) →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - walkKernel S u m m) x y‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) * prof η Cpr q x y u) →
      ∀ x y, ‖(X s - walkKernel S s m m) x y‖ ≤
        Cpw * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof η Cpr q x y s)
    (hCpq : 0 < Cpr * q) (hq : 0 ≤ q) (hs1 : (s : ℝ) ≤ 1) (hsη : 0 < 1 - (s : ℝ) + η)
    (hHs : heightLength (1 - s) η ≤ (M : ℝ) ^ b) (hε : 0 ≤ ε)
    (hFG : ∀ cj : Bool, ∀ u ≤ s,
      ForcingGood (cplx S) (fun v => pathX S z W gp cj v ω) u fun x y => ε * prof η Cpr q x y u)
    (hY0 : pathX S z W gp false 0 ω = m ^ 2 • 1)
    (hstop : ∀ u ≤ s, ∀ x y,
      ‖(pathX S z W gp false u ω - walkKernel S u m m) x y‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) * prof η Cpr q x y u)
    (hC1 : Cpw * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) ≤ Cfin * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M))
    (hC2 : ε ≤ Cfin * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M)) :
    GoodAt S z m W gp (fun x y => Cfin * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * prof η Cpr q x y s) s ω := by
  have hp : ∀ x y : Λ, 0 ≤ prof η Cpr q x y s := fun x y => (prof_pos hCpq hsη x y).le
  refine ⟨fun x y => ?_, fun sa hsa cj x y => ?_⟩
  · have h := repeated_clause hpw hCpq hq hs1 hsη hHs hε hY0 (hFG false s le_rfl).1
      (fun u hu x y => ((hFG false u hu).2 0 zero_le x y).2) hstop x y
    exact h.trans (mul_le_mul_of_nonneg_right hC1 (hp x y))
  · obtain ⟨h1, h2⟩ := (hFG cj s le_rfl).2 sa hsa x y
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hC2 (hp x y))⟩

/-- **The start**: `X_0 = m²` on a path started at zero. -/
lemma path_zero {cd : Cond} (hcd0 : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) {z m : ℂ}
    (hm1 : ‖m‖ ≤ 1) (hη0 : 0 ≤ z.im) {T c C Cpr q CH Cpos Cmom Cop Cq : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTη : z.im = 0 → T < 1) (hTb : 0 < 1 - T + z.im) (hc : 0 < c) (hsmall : 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1)
    {Ω : Type*} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {gp : ℝ≥0 → Ω → Λ → ℂ} {ω : Ω}
    (hW0 : ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0)
    (hok : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m 0 (coords W 0 ω) (gp 0 ω))
    (hpb : PointBounds (walkMatrix cd Λ) Cpr q Cq C c z 0 (input (walkMatrix cd Λ) (coords W 0 ω)) (gp 0 ω))
    (hok0 : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m 0 (0 : CubeDirection Λ M → ℝ) (fun _ => m))
    (hpb0 : PointBounds (walkMatrix cd Λ) Cpr q Cq C c z 0 (input (walkMatrix cd Λ) (0 : CubeDirection Λ M → ℝ))
      (fun _ => m))
    (hG0 : shiftedResolvent (input (walkMatrix cd Λ) (0 : CubeDirection Λ M → ℝ)) (walkMatrix cd Λ) 0 z (fun _ => m) =
      m • 1) :
    pathX (walkMatrix cd Λ) z W gp false 0 ω = m ^ 2 • 1 := by
  have hc0 : coords (Λ := Λ) W 0 ω = 0 := funext hW0
  rw [hc0] at hok hpb
  have B1 := (base_of_okAt (T := T) hη0 hT1 hTb le_rfl hT0 hok hpb).1
  have B2 := (base_of_okAt (T := T) hη0 hT1 hTb le_rfl hT0 hok0 hpb0).1
  have hg : gp 0 ω = fun _ => m :=
    uniq_path hcd0 hdeg hM hm1 hη0 hT1 hTη hTb hc hsmall hT0 (isHermitian_input _ _) B1 B2
  change twoRes (shiftedResolvent (input (walkMatrix cd Λ) (coords W 0 ω)) (walkMatrix cd Λ) ((0 : ℝ≥0) : ℝ) z (gp 0 ω))
    (shiftedResolvent (input (walkMatrix cd Λ) (coords W 0 ω)) (walkMatrix cd Λ) ((0 : ℝ≥0) : ℝ) z (gp 0 ω)) = _
  rw [hc0, hg, NNReal.coe_zero, hG0, twoRes_smul_one hM]

end QD.M6Repeated
