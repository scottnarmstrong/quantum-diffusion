module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Forms
public import QD.Defs.M10.Coupling
public import QD.Defs.Setting.Inputs
public import QD.Lib.M11FailMeasurable.Forms
public import QD.Lib.M11FailMeasurable.Cont
public import QD.Lib.GoodMeasurable

/-!
# Library: the event of Lemma 16.7 is null measurable in the inputs (proof of Proposition 16.3)

"Integrating the conditional failure bound of the first lemma gives a total exceptional probability at most `C_D r^{-D}`." The
integration over the random field needs the event of `QD.M11Interior.Stmt`, as a set of inputs `ω = (c, w)`, to be null
measurable for `inputLaw μ` (`nullMeasurableSet_interiorGood`, the statement `QD.PHomresp.NeedMeasurable` of Proposition 16.3).

Proof: on a sample space of (C3) inputs (`QD.Lib.HomogStat.C3Set`, measurable, of full measure) the
positive branch and the upper solutions are unique and the upper solutions exist, so `sol` on every auxiliary cube is measurable
(`measurable_sol`) and the positive branch has a measurable selection `pb`; each clause is measurable in its own lemma:
1. `∃ g, IsPositiveBranch …`: `QD.Lib.GoodMeasurable.measurableSet_exists_positiveBranch`.
2. `measurableSet_clauseDatum`: `Finpartition Λ` is finite, `IsDatumAtLevel` with `Z = []` does not depend on `ω`, and `Good` is
   monotone in `(𝖺, 𝖾)` (`good_mono`), so the existential is the value at the right ends (`QD.Lib.GoodMeasurable`).
3. the universal over positive branches is its value at `pb`;
   3a. `measurableSet_clauseForm`: the fields are `extField` of values in a finite-dimensional space, in which the condition is
       closed (`QD.Lib.M11FailMeasurable.Cont`), so a countable dense set suffices; at fixed fields the forms are measurable
       (`QD.Lib.M11FailMeasurable.Forms`).
   3b. `measurableSet_clauseMass`: finitely many far sites, measurable transpose sums and masses.
-/

@[expose] public section

open MeasureTheory Set

namespace QD.Lib.M11FailMeasurable

/-- The event of Lemma 16.7 (the body of `QD.M11Interior.Stmt`'s `P {ω | ¬ (…)}`) at the input `ω = (c, w)`: `H'` is the
cube input with `W(s_J) = √s_J w`, and the stationary inputs are `ω` itself. Byte-for-byte the definition
`QD.PHomresp.interiorGood` of `Proofs/PHomresp/NeedMeasurable.lean` (only the namespace differs). -/
def interiorGood (lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C : ℝ) {M : ℕ} (E : ℝ) (j : ℕ) (r : ℝ) (a₀ : Site)
    (sol : UpperSolMap M) (ω : Input M) : Prop :=
  let J := lengthJ M B j
  let n := ⌈r ^ 4⌉₊
  let Λ := cube a₀ n
  let cf := ω.1
  let S := walkMatrix cf Λ
  let far : Site → Prop := fun x => x ∈ Λ ∧ ∀ y : Site, y ∉ Λ → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)
  let cubeNorm : EdgeScalarField Site → ℝ := fun p =>
    √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))
  let H' := cubeInputOf ω.1 ω.2 Λ (timeOf J)
  let inp : Input M := ω
  (∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g) ∧
  (∃ (𝒢 : Finpartition Λ) (a e : ℝ), 0 ≤ a ∧ a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) ∧ 0 ≤ e ∧ e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) ∧
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [] ∧ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H') ∧
  ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
    (∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → far x) → (∀ x c, p' x c ≠ 0 → x ∈ Λ) →
      |cubeB cf a₀ n J E H' g p' p - statFormB sol E J inp p' p| ≤
        C * J ^ (-3 : ℝ) * cubeNorm p' * √(∑ᶠ x : Site, ∑ c, p x c ^ 2)) ∧
    ∀ x : Λ, far x.1 →
      |(transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E))) x).re -
        auxMass sol E J inp x.1| ≤ C * J ^ (-3 : ℝ)

variable {α : Type*} [MeasurableSpace α] {M : ℕ}

open QD.Lib.PairIncrement QD.Lib.GoodMeasurable QD.Lib.StatLattice

/-! ### The norms of the fields, continuous in the values on a finite set -/

lemma mem_of_extField_ne_zero {T : Finset Site} {v : T → Option (Fin 3) → ℝ} {x : Site} {c : Option (Fin 3)}
    (h : extField T v x c ≠ 0) : x ∈ T := by
  by_contra hx
  exact h (supp_extField T v x hx c)

lemma extField_restrict {T : Finset Site} {p : EdgeScalarField Site} (h : ∀ x c, p x c ≠ 0 → x ∈ T) :
    extField T (fun x c => p x.1 c) = p := by
  funext x c
  unfold extField
  split_ifs with hx
  · rfl
  · by_contra hne
    exact hx (h x c fun h0 => hne h0.symm)

lemma continuous_cubeNorm (Λ : Finset Site) : Continuous fun v : Λ → Option (Fin 3) → ℝ =>
    √(∑ x ∈ Λ, (extField Λ v x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then extField Λ v x (some i) ^ 2 else 0)) := by
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun x _ => ((continuous_extField Λ x none).pow 2).add
    (continuous_finsetSum _ fun i _ => ?_))
  by_cases h : x + coordVec i ∈ Λ
  · simp only [h, ↓reduceIte]
    exact (continuous_extField Λ x (some i)).pow 2
  · simp only [h, ↓reduceIte]
    exact continuous_const

lemma continuous_sqrt_finsum (T : Finset Site) :
    Continuous fun v : T → Option (Fin 3) → ℝ => √(∑ᶠ x : Site, ∑ c, extField T v x c ^ 2) := by
  have e : (fun v : T → Option (Fin 3) → ℝ => √(∑ᶠ x : Site, ∑ c, extField T v x c ^ 2)) =
      fun v => √(∑ x ∈ T, ∑ c, extField T v x c ^ 2) := by
    funext v
    rw [finsum_eq_sum_of_support_subset _ fun x hx => ?_]
    by_contra h
    exact hx (Finset.sum_eq_zero fun c _ => by rw [supp_extField T v x h c]; norm_num)
  rw [e]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun c _ =>
    (continuous_extField T x c).pow 2)

/-! ### The clauses -/

/-- **Clause 2** (the datum and `𝖦𝗈𝗈𝖽_J` with some `(𝖺, 𝖾)` in the intervals) is measurable, for (C3) inputs. -/
lemma measurableSet_clauseDatum (hM : 0 < M) {ω : α → Input M} (hω : Measurable ω) (hc : ∀ a x i, 0 ≤ (ω a).1 x i)
    (hdeg : ∀ a x, (ω a).1.degree x ≤ 1 / 2) (I : Set ℝ) (Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG E A Eb : ℝ) (j n : ℕ)
    (Λ : Finset Site) (hs0 : 0 ≤ timeOf (lengthJ M B j)) (hs1 : timeOf (lengthJ M B j) ≤ 1) :
    MeasurableSet {a | ∃ (𝒢 : Finpartition Λ) (x e : ℝ), 0 ≤ x ∧ x ≤ A ∧ 0 ≤ e ∧ e ≤ Eb ∧
      IsDatumAtLevel I M B Cbulk j Λ n E 𝒢 [] ∧
      GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (ω a).1 j E 𝒢 [] x e
        (cubeInputOf (ω a).1 (ω a).2 Λ (timeOf (lengthJ M B j)))} := by
  have hS := measurable_walk_input hω Λ
  have hH := measurable_of_measM (measM_cube_input hω Λ (timeOf (lengthJ M B j)))
  have hG : ∀ 𝒢 : Finpartition Λ, MeasurableSet {a | GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (ω a).1 j E 𝒢 [] A Eb
      (cubeInputOf (ω a).1 (ω a).2 Λ (timeOf (lengthJ M B j)))} := by
    intro 𝒢
    have h := measurableSet_inter_good hS hH MeasurableSet.univ Cpr ν₀ Cemp q₀ γ₃ CG (lengthJ M B j) E 𝒢 [] A Eb
      (fun a _ g g' h h' => QD.Lib.PositiveUnique.positiveBranch_unique hM
        (QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _) (hc a) (hdeg a) hs0 h h')
      (fun z a _ g g' h h' => QD.Lib.UpperUniqueHermitian.upperSolution_unique hM
        (QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _) (hc a) (hdeg a) hs0 hs1 h h')
    rw [univ_inter] at h
    exact h
  have e : {a | ∃ (𝒢 : Finpartition Λ) (x e : ℝ), 0 ≤ x ∧ x ≤ A ∧ 0 ≤ e ∧ e ≤ Eb ∧
      IsDatumAtLevel I M B Cbulk j Λ n E 𝒢 [] ∧
      GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (ω a).1 j E 𝒢 [] x e
        (cubeInputOf (ω a).1 (ω a).2 Λ (timeOf (lengthJ M B j)))} =
      ⋃ 𝒢 : Finpartition Λ, {a | (IsDatumAtLevel I M B Cbulk j Λ n E 𝒢 [] ∧ 0 ≤ A ∧ 0 ≤ Eb) ∧
        GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (ω a).1 j E 𝒢 [] A Eb
          (cubeInputOf (ω a).1 (ω a).2 Λ (timeOf (lengthJ M B j)))} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨𝒢, x, e, hx0, hxA, he0, heE, hD, hg⟩
      exact ⟨𝒢, ⟨hD, hx0.trans hxA, he0.trans heE⟩, good_mono hxA heE hg⟩
    · rintro ⟨𝒢, ⟨hD, hA, hE⟩, hg⟩
      exact ⟨𝒢, A, Eb, hA, le_rfl, hE, le_rfl, hD, hg⟩
  rw [e]
  exact MeasurableSet.iUnion fun 𝒢 => (MeasurableSet.const _).inter (hG 𝒢)

/-- **Clause 3a** (the bilinear comparison of `B^Λ` and `B_J` on fields at the far sites) is measurable at a measurable trace
field `pb`. -/
lemma measurableSet_clauseForm {ω : α → Input M} (hω : Measurable ω) {sol : UpperSolMap M} {E J : ℝ}
    (hsol : SolMeas sol J ω) (a₀ : Site) (n : ℕ) {H : α → Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ}
    (hH : MeasM H) {pb : α → cube a₀ n → ℂ} (hpb : Measurable pb) {far : Site → Prop}
    (hfar : ∀ x, far x → x ∈ cube a₀ n) (K : ℝ) (N N' : EdgeScalarField Site → ℝ)
    (hN : Continuous fun v : cube a₀ n → Option (Fin 3) → ℝ => N (extField (cube a₀ n) v))
    (hN' : ∀ T : Finset Site, Continuous fun v : T → Option (Fin 3) → ℝ => N' (extField T v)) :
    MeasurableSet {a | ∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → far x) →
      (∀ x c, p' x c ≠ 0 → x ∈ cube a₀ n) →
      |cubeB (ω a).1 a₀ n J E (H a) (pb a) p' p - statFormB sol E J (ω a) p' p| ≤ K * N p' * N' p} := by
  classical
  let F : Finset Site := (cube a₀ n).filter far
  have e : {a | ∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → far x) →
      (∀ x c, p' x c ≠ 0 → x ∈ cube a₀ n) →
      |cubeB (ω a).1 a₀ n J E (H a) (pb a) p' p - statFormB sol E J (ω a) p' p| ≤ K * N p' * N' p} =
      {a | ∀ v : (F → Option (Fin 3) → ℝ) × (cube a₀ n → Option (Fin 3) → ℝ),
        |cubeB (ω a).1 a₀ n J E (H a) (pb a) (extField (cube a₀ n) v.2) (extField F v.1) -
          statFormB sol E J (ω a) (extField (cube a₀ n) v.2) (extField F v.1)| ≤
          K * N (extField (cube a₀ n) v.2) * N' (extField F v.1)} := by
    ext a
    simp only [mem_ofPred_eq]
    constructor
    · intro h v
      exact h _ _ (fun x c hx => (Finset.mem_filter.1 (mem_of_extField_ne_zero hx)).2)
        (fun x c hx => mem_of_extField_ne_zero hx)
    · intro h p p' hp hp'
      have e1 : extField F (fun x c => p x.1 c) = p :=
        extField_restrict fun x c hx => Finset.mem_filter.2 ⟨hfar x (hp x c hx), hp x c hx⟩
      have e2 : extField (cube a₀ n) (fun x c => p' x.1 c) = p' := extField_restrict hp'
      have h' := h ((fun x c => p x.1 c), fun x c => p' x.1 c)
      dsimp only at h'
      rwa [e1, e2] at h'
  rw [e]
  refine measurableSet_forall_of_isClosed (fun v => ?_) (fun a => ?_)
  · exact measurableSet_le (continuous_abs.measurable.comp ((measurable_cubeB hω.fst a₀ n J E hH hpb _ _).sub
      (measurable_statFormB hω hsol _ _))) measurable_const
  · have hu : ∀ v : (F → Option (Fin 3) → ℝ) × (cube a₀ n → Option (Fin 3) → ℝ),
        Supp (cube a₀ n) (extField (cube a₀ n) v.2) := fun v => supp_extField _ _
    have hv : ∀ v : (F → Option (Fin 3) → ℝ) × (cube a₀ n → Option (Fin 3) → ℝ),
        Supp (cube a₀ n) (extField F v.1) := fun v x hx c =>
      supp_extField F v.1 x (fun h => hx (Finset.mem_filter.1 h).1) c
    have huc : ∀ y c, Continuous fun v : (F → Option (Fin 3) → ℝ) × (cube a₀ n → Option (Fin 3) → ℝ) =>
        extField (cube a₀ n) v.2 y c := fun y c => (continuous_extField _ y c).comp continuous_snd
    have hvc : ∀ y c, Continuous fun v : (F → Option (Fin 3) → ℝ) × (cube a₀ n → Option (Fin 3) → ℝ) =>
        extField F v.1 y c := fun y c => (continuous_extField F y c).comp continuous_fst
    exact isClosed_le ((continuous_cubeB _ a₀ n J E _ _ hu hv huc hvc).sub
      (continuous_statFormB sol E J _ hu hv huc hvc)).abs
      ((continuous_const.mul (hN.comp continuous_snd)).mul ((hN' F).comp continuous_fst))

/-- **Clause 3b** (the mass comparison at the far sites) is measurable at a measurable trace field `pb`. -/
lemma measurableSet_clauseMass {ω : α → Input M} {sol : UpperSolMap M} {E J : ℝ} (hsol : SolMeas sol J ω)
    {Λ : Finset Site} {pb : α → Λ → ℂ} (hpb : Measurable pb) (far : Site → Prop) (K : ℝ) :
    MeasurableSet {a | ∀ x : Λ, far x.1 →
      |(transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio (pb a) (vStarReal E))) x).re -
        auxMass sol E J (ω a) x.1| ≤ K} :=
  mset_forall fun x => mset_imp fun _ => measurableSet_le (continuous_abs.measurable.comp
    ((Complex.measurable_re.comp (measurable_transposeSum _ _ hpb x)).sub (measurable_auxMass hsol x.1)))
    measurable_const

/-! ### The event -/

/-- **The event is measurable for inputs satisfying (C3)**, depending measurably on a sample. -/
theorem measurableSet_interiorGood_of (hM : 0 < M) {ω : α → Input M} (hω : Measurable ω)
    (hc : ∀ a x i, 0 ≤ (ω a).1 x i) (hdeg : ∀ a x, (ω a).1.degree x ≤ 1 / 2)
    (lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C E : ℝ) (j : ℕ) (r : ℝ) (a₀ : Site) (sol : UpperSolMap M)
    (hs0 : 0 ≤ timeOf (lengthJ M B j)) (hs1 : timeOf (lengthJ M B j) ≤ 1) (hz : 0 < (auxParam E (lengthJ M B j)).im)
    (hsol : IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol) :
    MeasurableSet {a | interiorGood lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C E j r a₀ sol (ω a)} := by
  have hS := measurable_walk_input hω (cube a₀ ⌈r ^ 4⌉₊)
  have hHm := measM_cube_input hω (cube a₀ ⌈r ^ 4⌉₊) (timeOf (lengthJ M B j))
  have hH := measurable_of_measM hHm
  have hsolm : SolMeas sol (lengthJ M B j) ω := fun Λ' => measurable_sol hM hω hc hdeg hs0 hs1 hz hsol Λ'
  obtain ⟨pb, hpbm, hpb⟩ := exists_measurable_positiveBranch hS hH (timeOf (lengthJ M B j)) E MeasurableSet.univ
    (fun a _ g g' h h' => QD.Lib.PositiveUnique.positiveBranch_unique hM
      (QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _) (hc a) (hdeg a) hs0 h h')
  have h1 := measurableSet_exists_positiveBranch hS hH (timeOf (lengthJ M B j)) E
  have h2 := measurableSet_clauseDatum hM hω hc hdeg (Set.Icc lo hi) Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG E
    ((M : ℝ) ^ (-(0.45 : ℝ))) ((M : ℝ) ^ (-(0.41 : ℝ))) j ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊) hs0 hs1
  have h3a := measurableSet_clauseForm (E := E) hω hsolm a₀ ⌈r ^ 4⌉₊ hHm hpbm
    (far := fun x => x ∈ cube a₀ ⌈r ^ 4⌉₊ ∧ ∀ y : Site, y ∉ cube a₀ ⌈r ^ 4⌉₊ →
      lengthJ M B j ^ (102 : ℝ) ≤ (supDist x y : ℝ)) (fun x hx => hx.1) (C * lengthJ M B j ^ (-3 : ℝ))
    (fun p => √(∑ x ∈ cube a₀ ⌈r ^ 4⌉₊, (p x none ^ 2 +
      ∑ i : Fin 3, if x + coordVec i ∈ cube a₀ ⌈r ^ 4⌉₊ then p x (some i) ^ 2 else 0)))
    (fun p => √(∑ᶠ x : Site, ∑ c, p x c ^ 2)) (continuous_cubeNorm _) continuous_sqrt_finsum
  have h3b := measurableSet_clauseMass (E := E) hsolm hpbm (fun x => x ∈ cube a₀ ⌈r ^ 4⌉₊ ∧ ∀ y : Site,
    y ∉ cube a₀ ⌈r ^ 4⌉₊ → lengthJ M B j ^ (102 : ℝ) ≤ (supDist x y : ℝ)) (C * lengthJ M B j ^ (-3 : ℝ))
  refine (h1.inter (h2.inter (h3a.inter h3b))).congr ?_
  ext a
  simp only [mem_inter_iff, mem_ofPred_eq, interiorGood]
  constructor
  · rintro ⟨⟨g, hg⟩, hD, hF, hMass⟩
    refine ⟨⟨g, hg⟩, hD, fun g' hg' => ?_⟩
    rw [← hpb a (mem_univ a) g' hg']
    exact ⟨hF, hMass⟩
  · rintro ⟨⟨g, hg⟩, hD, h3⟩
    obtain ⟨hF, hMass⟩ := h3 (pb a) (by rw [hpb a (mem_univ a) g hg]; exact hg)
    exact ⟨⟨g, hg⟩, hD, hF, hMass⟩

/-- **The event of Lemma 16.7 is null measurable in the inputs** (the statement `QD.PHomresp.NeedMeasurable` of
Proposition 16.3 ). -/
theorem nullMeasurableSet_interiorGood : ∀ (μ : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
    ∀ (lo hi : ℝ), -2 < lo → lo ≤ hi → hi < 2 →
    ∀ (Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C : ℝ) (M : ℕ), 0 < M → 1 < B →
    ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (r : ℝ) (a₀ : Site),
      18 ≤ lengthJ M B j → lengthJ M B j ^ (200 : ℝ) ≤ r →
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      NullMeasurableSet {ω : Input M | interiorGood lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C E j r a₀ sol ω}
        (inputLaw μ) := by
  intro μ cstar Rdep hμ lo hi _ _ _ Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C M hM _ E _ j r a₀ hJ _ sol hsol
  obtain ⟨-, hc0, -, -, -, -, hell⟩ := hμ
  have hJ1 : (1 : ℝ) ≤ lengthJ M B j := le_trans (by norm_num) hJ
  have hr0 : 0 ≤ lengthJ M B j ^ (-2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hJ1) _
  have hr1 : lengthJ M B j ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf (lengthJ M B j) := by
    unfold timeOf
    linarith
  have hs1 : timeOf (lengthJ M B j) ≤ 1 := by
    unfold timeOf
    linarith
  have hz : 0 < (auxParam E (lengthJ M B j)).im := by
    simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hJ1) _
  set G := QD.Lib.HomogStat.C3Set (M := M) cstar
  have hGm : MeasurableSet G := QD.Lib.HomogStat.measurableSet_C3Set cstar
  have hT := measurableSet_interiorGood_of hM (ω := fun a : G => a.1) measurable_subtype_coe
    (fun a x i => hc0.le.trans (a.2.1 x i)) (fun a => a.2.2) lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C E j r a₀ sol
    hs0 hs1 hz hsol
  have hT' : MeasurableSet (G ∩ {ω : Input M | interiorGood lo hi Cpr Cbulk ν₀ Cemp q₀ B γ₃ CG C E j r a₀ sol ω}) := by
    rw [← Subtype.image_preimage_coe]
    exact hGm.subtype_image hT
  have hae : ∀ᵐ ω ∂(inputLaw μ : Measure (Input M)), ω ∈ G := QD.Lib.HomogStat.ae_fst hell
  refine hT'.nullMeasurableSet.congr ?_
  filter_upwards [hae] with ω hω
  change (ω ∈ G ∧ _) = _
  simp only [hω, true_and]
  rfl

end QD.Lib.M11FailMeasurable
