module

public import QD.Proofs.Propagation.BadPersistGood
public import QD.Proofs.Propagation.CommonStop
public import QD.Proofs.Propagation.Consts
public import QD.Lib.M6Path

/-!
# Proposition 11.1, Step 3: Proposition 8.11 with a patched start

proof of Proposition 11.1 ("Apply Proposition 8.11 to each upper parameter in the tests for the continuation of
Definition 8.2, with `C_cor = 1`. There are no corrections ... The initial ratios are below `1/8` by Lemma 11.2"). Proposition 8.11
asks its hypotheses at `s_in` for every path. The start is patched on the paths whose start
is not good (`StartGood`, a set known at `s_J` by `measurableSet_startGood`): there the input starts at the value of a fixed good
path and is continued with the same Brownian increments (`regInput`). This is an input path in the sense of Definition 8.1 with no
corrections (`isInputPath_regInput`), every path starts well, and on the good paths nothing changes. The conclusion
(`persist_event`): outside an event of conditional probability at most `exp(-J^{4·10⁻⁵})` given `ℱ_{s_J}`, at every good start
the tests hold with the factor `3/4` up to the exit time of Definition 8.10 (`PersistOK`), which feeds `le_exitTime_of_mem`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The tests with the factor `3/4` up to the exit time of Definition 8.10 (for the continuation, canonical branches), along a
path. -/
def PersistOK (S : Matrix Λ Λ ℝ) (n : ℕ) (J R ε₂ η : ℝ) (z : ℂ) (sJ sF : ℝ≥0) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ u : ℝ≥0, sJ ≤ u → (u : ℝ) ≤ M4.exitTime sJ sF (okAt true n J R ε₂ η (mscOf z) z S J sJ sF (10 ^ 9) qStar Cd further
      (fun _ => 0) (branchOf S (H sJ) sJ z) (resOf S (H sJ) sJ z) H (fun u => branchOf S (H u) u z)) →
    M4.ContinuationTests (3 / 4) S (branchOf S (H sJ) sJ z) (resOf S (H sJ) sJ z) (resOf S (H u) u z) n J η u sJ sF qStar
      Cd further

lemma sJ_lt_sF (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : (sJ : ℝ) < sF := by
  have hJ2 := hst.two_le
  have hJpos : (0 : ℝ) < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [hst.timeJ, hst.timeF, timeOf, M7.finalTime]
  split_ifs
  · have h90 : J < (n : ℝ) := by
      have h1 : J ^ (1 : ℝ) < J ^ (90 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      linarith [hst.setup.2.2.2.1]
    have := Real.rpow_lt_rpow_of_neg (by linarith) h90 (show (-2 : ℝ) < 0 by norm_num)
    linarith
  · linarith

lemma half_le_sJ (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : (1 / 2 : ℝ) ≤ sJ := by
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hst.two_le (show (-2 : ℝ) ≤ 0 by norm_num)
  have e : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
  rw [e] at h
  rw [hst.timeJ, timeOf]
  linarith

lemma nu_le (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : ν₀ ≤ 1 / 10 ^ 16 := by
  have h := hst.setup.2.2.1
  have e : (10 : ℝ) ^ (-16 : ℝ) = 1 / 10 ^ 16 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    norm_num
  rwa [e] at h

lemma isHermitian_regInput {S : Matrix Λ Λ ℝ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ∀ ω, (H' sJ ω).IsHermitian) (t : ℝ≥0) (ω : Ω) :
    (regInput S W' H' sJ t ω).IsHermitian :=
  (h ω).add (QD.Lib.M6Path.isHermitian_input S fun ι => W' ι.toLattice t ω - W' ι.toLattice sJ ω)

/-- The continued input is an input path of Definition 8.1 with no corrections. -/
lemma isInputPath_regInput {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i t, Measurable[ℱ t] (W' i t)) {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH0 : Measurable[ℱ sJ] (H' sJ)) (hHerm : ∀ ω, (H' sJ ω).IsHermitian) :
    M4.IsInputPath ℱ S W' (regInput S W' H' sJ) sJ sF ∅ := by
  refine ⟨fun t ht => absurd ht (by simp), fun s hs _ => ⟨measurable_regInput hH0 hW hs, isHermitian_regInput hHerm s⟩,
    fun s t _ _ _ _ ω => ?_⟩
  simp only [regInput, hermitianBM, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  abel

/-- **Proposition 8.11 at the parameter `z`, with a patched start.** -/
theorem persist_event (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ}
    (hqP : persistQ hy B ≤ qStar) (hq1 : 1 ≤ qStar) {Cd : ℝ} (hCdP : persistCfam hy B qStar ≤ Cd) (hCd : 100 ≤ Cd)
    {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ persistCfam hy B F.1 ≤ F.2)
    (hJ : persistL0 hy B qStar Cd further ≤ J) {ε₂ : ℝ} (hε0 : 0 < ε₂) (hε : ε₂ ≤ persistEps hy B)
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W')
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH0 : Measurable[ℱ sJ] (H' sJ))
    (hHerm : ∀ ω, (H' sJ ω).IsHermitian) (hrk : ∀ ω, IsRangeOne (H' sJ ω)) {z : ℂ} (hz : z ∈ U) :
    ∃ E : Set Ω, (∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
        P (A ∩ E) ≤ ENNReal.ofReal (Real.exp (-(J ^ (4 / 10 ^ 5 : ℝ)))) * P A) ∧
      ∀ ω ∉ E, StartGood (walkMatrix c Λ) n J η sJ sF qStar Cd (ciCw hy B) further z (H' sJ ω) →
        PersistOK (walkMatrix c Λ) n J (J ^ ν₀) ε₂ η z sJ sF qStar Cd further
          (fun t => regInput (walkMatrix c Λ) W' H' sJ t ω) := by
  classical
  have : IsProbabilityMeasure P := hW.1
  obtain ⟨E, η'⟩ := z
  have hη' : η' = η := hst.im_eq _ hz
  subst hη'
  set S := walkMatrix c Λ with hS
  set Gd := {ω | StartGood S n J η' sJ sF qStar Cd (ciCw hy B) further ⟨E, η'⟩ (H' sJ ω)} with hGd
  by_cases hne : ∃ ωg, ωg ∈ Gd
  swap
  · exact ⟨∅, fun A _ => by simp, fun ω _ hω => absurd ⟨ω, hω⟩ hne⟩
  obtain ⟨ωg, hωg⟩ := hne
  have hpos : 0 < 1 - (sJ : ℝ) + η' := hst.pos_of_le (sJ_lt_sF hst).le
  have hGm : MeasurableSet[ℱ sJ] Gd :=
    measurableSet_startGood (by linarith) (fun F hF => by linarith [(hfur F hF).2.1]) hpos hH0
  set H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => if ω ∈ Gd then H' sJ ω else H' sJ ωg with hH₀
  set Hp := regInput S W' (fun _ => H₀) sJ with hHp
  have hH₀m : Measurable[ℱ sJ] H₀ := Measurable.ite hGm hH0 measurable_const
  have hH₀h : ∀ ω, (H₀ ω).IsHermitian := fun ω => by
    simp only [hH₀]; split_ifs; exacts [hHerm ω, hHerm ωg]
  have hH₀r : ∀ ω, IsRangeOne (H₀ ω) := fun ω => by
    simp only [hH₀]; split_ifs; exacts [hrk ω, hrk ωg]
  have hstart : ∀ ω, Hp sJ ω = H₀ ω := fun ω => congrFun (regInput_start S W' (fun _ => H₀) sJ) ω
  have hgood : ∀ ω, StartGood S n J η' sJ sF qStar Cd (ciCw hy B) further ⟨E, η'⟩ (Hp sJ ω) := fun ω => by
    rw [hstart]
    simp only [hH₀]
    split_ifs with h
    exacts [h, hωg]
  have hsJ1 : (sJ : ℝ) ≤ 1 := (sJ_lt_sF hst).le.trans hst.sF_le_one
  have hbr : ∀ ω, M4.IsStabilityBranch (Hp sJ ω) S sJ ⟨E, η'⟩ (branchOf S (Hp sJ ω) sJ ⟨E, η'⟩) ∧
      M4.ContinuationTests (1 / 8) S (branchOf S (Hp sJ ω) sJ ⟨E, η'⟩) (resOf S (Hp sJ ω) sJ ⟨E, η'⟩)
        (resOf S (Hp sJ ω) sJ ⟨E, η'⟩) n J η' sJ sJ sF qStar Cd further ∧
      M4.PersistP1 η' J Cd (ciCw hy B) n S (branchOf S (Hp sJ ω) sJ ⟨E, η'⟩) := fun ω => by
    obtain ⟨hh, g, hb, ht, hp⟩ := hgood ω
    have e := branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hh sJ.2 hsJ1 hb
    rw [← hS] at e
    subst e
    exact ⟨hb, ht, hp⟩
  have hset : M4.IsOrbitalSetting P ℱ c B.cstar n W' (Set.Icc B.a B.b) ν₀ J ⟨E, η'⟩ sJ sJ sF (Hp sJ)
      (fun ω => branchOf S (Hp sJ ω) sJ ⟨E, η'⟩) Hp ∅ :=
    ⟨⟨B.hc0, B.hc1, hst.hc, hst.hdeg⟩, hst.cube, hW, ⟨hst.re _ hz, hst.eta_nonneg, hst.eta_le_one, half_le_sJ hst, le_rfl,
      sJ_lt_sF hst, hst.sF_le_one, fun h => hst.sF_lt_one h, hst.two_le, hst.setup.2.1, nu_le hst⟩,
      measurable_regInput hH₀m hW.2.2.2.1 le_rfl, fun ω => ⟨isHermitian_regInput hH₀h sJ ω, (hbr ω).1⟩,
      isInputPath_regInput hW.2.2.2.1 hH₀m hH₀h⟩
  have hsys : ∀ ω, M4.ContinuationSystem J J (M3.lengthR J ν₀) sJ ∅ (Hp sJ ω) qStar Cd further := fun ω =>
    ⟨rfl, hst.timeJ.ge, (le_max_left _ _).trans hst.setup.2.2.2.2, rfl, hstart ω ▸ hH₀r ω, hq1, by linarith,
      fun F hF => ⟨(hfur F hF).1, (hfur F hF).2.1⟩⟩
  have hbound := ((((hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.2 (ciCw hy B)
      (one_le_ciCw hy B)).choose_spec.2 (10 ^ 9)).choose_spec.2 1 le_rfl qStar hqP Cd further).choose_spec.2
      ν₀ hst.setup.2.1 (nu_le hst) J (by rw [← persistL0_of hqP]; exact hJ) ε₂ hε0 hε n Λ c M hM E η' sJ sJ sF true J ∅
      (fun _ => 0) 0 Ω mΩ P ℱ W' (Hp sJ) (fun ω => branchOf S (Hp sJ ω) sJ ⟨E, η'⟩) Hp
      (fun t ω => branchOf S (Hp t ω) t ⟨E, η'⟩) Hp (fun t ω => branchOf S (Hp t ω) t ⟨E, η'⟩) hset
      (fun _ => ⟨hsys, hCdP, fun F hF => (hfur F hF).2.2⟩) (fun h => by cases h) (fun t ω h => branchOf_spec h)
      (Filter.Eventually.of_forall fun ω t ht => absurd ht (by simp)) (fun t ht => absurd ht (by simp))
      (fun _ ω => (hbr ω).2.2) (fun h => by cases h) (fun h => by cases h) (fun ω => (hbr ω).2.1)
  refine ⟨_, hbound, fun ω hω hg u hu hex => ?_⟩
  have hpath : (fun t => Hp t ω) = fun t => regInput S W' H' sJ t ω := by
    funext t
    simp only [hHp, regInput, hH₀, (show ω ∈ Gd from hg), ↓reduceIte]
  have key : PersistOK S n J (J ^ ν₀) ε₂ η' ⟨E, η'⟩ sJ sF qStar Cd further (fun t => Hp t ω) :=
    fun u hu hex => by_contra fun hne => hω ⟨u, hu, hex, hne⟩
  rw [hpath] at key
  exact key u hu hex

end QD.Propagation
