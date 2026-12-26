module

public import QD.Statements.M14.M14Hopping
public import QD.Statements.M14.M14Exterior
public import QD.Statements.M10.PCut
public import QD.Statements.M14.OutwardRaysClaim
public import QD.Proofs.M14Hopping.Shell
public import QD.Proofs.M14Hopping.Shells
public import QD.Proofs.M14Hopping.Setting
public import QD.Lib.CubeLaw
public import QD.Lib.LengthLarge
public import QD.Lib.DirectionsCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 19.7 (outward hopping) 

The hopping block from the shell `𝒮_k` to `𝒮_{k+1}` is read on the cube `Λ'`. Its action on a fixed vector is a circular
Gaussian vector, independent of the exterior resolvent `G^e`; the frames of Lemma 19.6 on the neighbours `𝒜⁺` of the
support (`OutwardRaysClaim`: `|𝒜⁺| ≥ |𝒜| + 1`) give the small-ball bound (`GaussBallClaim`), and nets of the unit spheres give
the
uniform bound (`shell_lemma`). The block norms are those of Proposition 15.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ENNReal ComplexOrder
open QD.Lib.BlockEvent QD.Lib.ShellSets
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

/-- The conditions on the length used by the proof. -/
def LargeJ (l : ℕ) (νe X Y J : ℝ) : Prop :=
  2 ≤ J ∧ 2 * (l : ℝ) + 5 ≤ J ∧ 1 ≤ Real.log J ∧ X ≤ J ^ νe ∧ Y * Real.log J ≤ J ^ νe

lemma eventually_largeJ (l : ℕ) {νe : ℝ} (hνe : 0 < νe) (X Y : ℝ) : ∀ᶠ J : ℝ in atTop, LargeJ l νe X Y J := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * (l : ℝ) + 5),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, (tendsto_rpow_atTop hνe).eventually_ge_atTop X,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow Y hνe] with J h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The block bound `b_n` of Proposition 15.1 for the cube of side `⌈J^{80}⌉`, times a constant, is below
`J^{ν_e}`. -/
lemma cutBound_le {J CD K2 νe : ℝ} {M : ℕ} (hJ : 2 ≤ J) (hlog : 1 ≤ Real.log J) (hM : 1 ≤ M) (hK : 0 ≤ K2)
    (h : 10 * K2 * |CD| * Real.log J ≤ J ^ νe) : K2 * |cutBound CD ⌈J ^ (80 : ℝ)⌉₊ M| ≤ J ^ νe := by
  have hJ0 : 0 < J := by linarith
  set n := ⌈J ^ (80 : ℝ)⌉₊ with hn
  have h80 : 1 ≤ J ^ (80 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := h80.trans (Nat.le_ceil _)
  have hn81 : (n : ℝ) ≤ J ^ (81 : ℝ) := by
    have h1 : (n : ℝ) ≤ J ^ (80 : ℝ) + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans h80)).le
    have h2 : J ^ (81 : ℝ) = J ^ (80 : ℝ) * J := by
      rw [show (81 : ℝ) = 80 + 1 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
    have h3 := mul_le_mul_of_nonneg_left hJ (zero_le_one.trans h80)
    have h4 : J ^ (80 : ℝ) + 1 ≤ J ^ (80 : ℝ) * 2 := by linarith
    exact (h1.trans h4).trans (h3.trans h2.ge)
  have hlogn : Real.log n ≤ 81 * Real.log J := by
    have h1 := Real.log_le_log (by linarith) hn81
    rwa [Real.log_rpow hJ0] at h1
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsqrt : √(Real.log n / M) ≤ 9 * Real.log J := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h1 : Real.log n / M ≤ Real.log n := div_le_self hlogn0 (by exact_mod_cast hM)
    have h2 : Real.log J ≤ Real.log J ^ 2 := le_self_pow₀ hlog two_ne_zero
    have e : (9 * Real.log J) ^ 2 = 81 * Real.log J ^ 2 := by ring
    linarith
  have h1 : |cutBound CD n M| ≤ 10 * |CD| * Real.log J := by
    have h0 : 0 ≤ 1 + √(Real.log n / M) := by positivity
    rw [cutBound, abs_mul, abs_of_nonneg h0]
    have h2 : 1 + √(Real.log n / M) ≤ 10 * Real.log J := by linarith
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h1 hK).trans (le_trans (le_of_eq ?_) h)
  ring

/-- Proposition 15.1 on the cube, transported to the time `s ≤ 1`. -/
lemma measure_blocks_le (hCut : QD.PCut.Stmt) : ∃ CD : ℝ → ℝ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ D : ℝ, 0 < D → ∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n → ∀ s : ℝ≥0, s ≤ 1 →
      P {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix c Λ) W s ω) x y) ≤ cutBound (CD D) n M} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-D)) := by
  obtain ⟨_, _, _, _, CD, h⟩ := hCut
  refine ⟨CD, fun cstar hc0 hc12 c hc hdeg M hM Ω mΩ P ℱ W hW D hD n Λ hn hΛ s hs => ?_⟩
  obtain ⟨-, -, h3⟩ := h cstar hc0 hc12 c hc hdeg M hM Ω mΩ P ℱ W hW
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hlaw := fun t : ℝ≥0 => QD.Lib.CubeLaw.map_hermitianBM (Λ := Λ) hW (walkMatrix c Λ)
    (QD.Lib.Walk.walkMatrix_symm (cf := c) (Λ := Λ)) (fun _ _ => QD.Lib.CubeLaw.walk_far c hc' hdeg) t
  set sd : ℝ≥0 → Λ × Fin M → Λ × Fin M → ℝ := fun t p q => √((t : ℝ) * walkMatrix c Λ p.1 q.1 / M) with hsd
  set Bad : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    {A | ¬ ∀ x y : Λ, matOpNorm (block A x y) ≤ cutBound (CD D) n M} with hBad
  have e : sd s = fun p q => √(s : ℝ) * sd 1 p q := by
    funext p q
    simp only [hsd, NNReal.coe_one, one_mul]
    rw [mul_div_assoc, Real.sqrt_mul (NNReal.coe_nonneg s)]
  have hsq : √(s : ℝ) ≤ 1 := by
    have h1 : √(s : ℝ) ≤ √1 := Real.sqrt_le_sqrt (by exact_mod_cast hs)
    rwa [Real.sqrt_one] at h1
  have h1 : gaussMatLaw (sd s) Bad ≤ gaussMatLaw (sd 1) Bad := by
    rw [e]
    exact gaussMatLaw_blocks_le (sd 1) (Real.sqrt_nonneg _) hsq _
  refine (Measure.le_map_apply (hlaw s).1.aemeasurable Bad).trans ?_
  rw [(hlaw s).2]
  refine h1.trans ?_
  have hm : MeasurableSet Bad := measurableSet_blocks _
  rw [← (hlaw 1).2, Measure.map_apply (hlaw 1).1 hm]
  refine (measure_mono fun ω hω => ?_).trans (h3 D hD n Λ hn hΛ)
  change ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix c Λ) W 1 ω) x y) ≤ cutBound (CD D) n M at hω
  exact fun hall => hω hall.2.1

theorem proof : QD.M14Exterior.Stmt → QD.PCut.Stmt → QD.GaussBallClaim.Stmt → QD.OutwardRaysClaim.Stmt →
    QD.M14Hopping.Stmt := by
  intro hExt hCut hGB hRays cstar hc0 hc12 a'' b'' ha'' hab'' hb''
  obtain ⟨ν0m, γ2m, hν0m, hγ2m, Cemp₀, qStar₀, m₀, H⟩ := hExt cstar hc0 hc12 a'' b'' ha'' hab'' hb''
  refine ⟨ν0m, γ2m, hν0m, hγ2m, Cemp₀, qStar₀, m₀, ?_⟩
  intro p hp k1 k2 k3 k4 h5 h6 Cemp h7 h8 h9 h10 l a' b' h11 h12 h13 ν5 hν5
  obtain ⟨νx, hνx, Hx⟩ := H p hp k1 k2 k3 k4 h5 h6 Cemp h7 h8 h9 h10 l a' b' h11 h12 h13
  have hB : 1 ≤ p.B := by
    have h1 : 26000 * 10 ^ 16 < p.b₃ := hp.2.2.2.1
    have h2 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : 1000 * p.b₃ ≤ max (300 * 10 ^ 9 * p.b₁ * p.b₃) (max (1000 * p.b₃)
        (max (1000 * p.b₅) (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  set K : ℕ := (2 * l + 3) ^ 3 with hK
  set ν0 : ℝ := ν5 / (4 * (100 * ((K : ℝ) + 1)) ^ (K + 1)) with hν0def
  have hν0 : 0 < ν0 := by positivity
  have hladder : ν0 * (100 * ((K : ℝ) + 1)) ^ (K + 1) = ν5 / 4 := by
    have : (100 * ((K : ℝ) + 1)) ^ (K + 1) ≠ 0 := by positivity
    rw [hν0def]
    field_simp
  refine ⟨min νx (ν0 / 200), lt_min hνx (by positivity), fun νe hνe hνle D' hD' => ?_⟩
  obtain ⟨M₁, C₁, Hx'⟩ := Hx νe hνe (hνle.trans (min_le_left _ _)) D' hD'
  have hνe0 : 200 * νe ≤ ν0 := by
    have := hνle.trans (min_le_right _ _)
    linarith
  obtain ⟨CD, hblocks⟩ := measure_blocks_le hCut
  set X : ℝ := 8 * Real.exp 1 / cstar + 9 + 8 * ((K : ℝ) + 2) with hX
  set Y : ℝ := 10 * (K : ℝ) ^ 2 * |CD (D' / 80)| with hY
  have hlarge : ∀ᶠ M : ℕ in atTop, M₁ ≤ M ∧ 6 ≤ M ∧ D' / ν0 ≤ (M : ℝ) ∧
      ∀ j, LargeJ l νe X Y (lengthJ M p.B j) := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop 6,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (D' / ν0),
      QD.Lib.LengthLarge.eventually_forall_lengthJ hB (eventually_largeJ l hνe X Y)] with M a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hlarge
  set N0 : ℝ := (K + 1) * 2 ^ K with hN0
  refine ⟨M₀, max C₁ 0 + 1 + ((l : ℝ) + 2) * N0, ?_⟩
  intro M hM c hc hdeg Ω mΩ P ℱ W hW j hj E hE x₀ J Λ' hΛ' H' 𝓑 Ge
  obtain ⟨hM1, hM6, hMD, hJall⟩ := hM₀ M hM
  obtain ⟨hJ2, hJl, hlog, hXJ, hYJ⟩ : LargeJ l νe X Y J := hJall j
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hD : D' ≤ M * ν0 := (div_le_iff₀ hν0).1 hMD
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  -- the time `s_J`
  set t : ℝ≥0 := (timeOf J).toNNReal with ht
  have htime : 1 / 2 ≤ timeOf J ∧ timeOf J ≤ 1 := by
    have h1 : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by
      rw [Real.rpow_neg hJ0.le, Real.rpow_two]
    have h2 : (J ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (hJ2.trans (le_self_pow₀ hJ1 (by norm_num)))
    have h3 : 0 ≤ (J ^ 2)⁻¹ := by positivity
    rw [timeOf, h1]
    constructor <;> linarith
  have htR : (t : ℝ) = timeOf J := Real.coe_toNNReal _ (by linarith [htime.1])
  have ht1 : t ≤ 1 := by
    rw [← NNReal.coe_le_coe, htR, NNReal.coe_one]
    exact htime.2
  -- the law of `H'`
  have hlaw := QD.Lib.CubeLaw.map_hermitianBM (Λ := Λ') hW (walkMatrix c Λ')
    (QD.Lib.Walk.walkMatrix_symm (cf := c) (Λ := Λ')) (fun _ _ => QD.Lib.CubeLaw.walk_far c hc' hdeg) t
  set sd : Λ' × Fin M → Λ' × Fin M → ℝ := fun p q => √((t : ℝ) * walkMatrix c Λ' p.1 q.1 / M) with hsd
  have hH'm : AEMeasurable H' P := hlaw.1.aemeasurable
  have hH'law : P.map H' = gaussMatLaw sd := hlaw.2
  have hH'h : ∀ ω, (H' ω).IsHermitian := fun ω => QD.Lib.M6Path.isHermitian_input (walkMatrix c Λ')
    (fun ι : CubeDirection Λ' M => W ι.toLattice t ω)
  -- the cube and the shells
  set n : ℕ := ⌈J ^ (80 : ℝ)⌉₊ with hn
  have hJn : J ≤ (n : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 80 by norm_num)
    rwa [Real.rpow_one] at h1
  have hln : 2 * l + 5 ≤ n := by
    have : (2 * (l : ℝ) + 5) ≤ n := hJl.trans hJn
    exact_mod_cast this
  have hsub : ∀ k ≤ l + 1, shellSet x₀ k ⊆ Λ' := fun k hk => shellSet_subset_cube hΛ' hln hk
  have hsubB : shellBall x₀ l ⊆ Λ' := shellBall_subset_cube hΛ' hln
  set emb : ∀ U : Finset Site, U ⊆ Λ' → U × Fin M → Λ' × Fin M := fun U h q => (⟨q.1.1, h q.1.2⟩, q.2) with hemb
  have hembi : ∀ U h, Function.Injective (emb U h) := fun U h q q' e => by
    have h1 := Prod.mk.inj e
    exact Prod.ext (Subtype.ext (congrArg (fun z : Λ' => (z : Site)) h1.1)) h1.2
  have hcomp : ∀ (A : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (U V : Finset Site) (hU : U ⊆ Λ') (hV : V ⊆ Λ'),
      matCompress (cubeToMat A) U V = A.submatrix (emb U hU) (emb V hV) := by
    intro A U V hU hV
    ext q q'
    change cubeToMat A (q.1.1, q.2) (q'.1.1, q'.2) = A (emb U hU q) (emb V hV q')
    rw [cubeToMat, dite_eq_left (hU q.1.2), dite_eq_left (hV q'.1.2)]
  have h𝓑 : ∀ q : Λ' × Fin M, q ∈ 𝓑 ↔ q.1.1 ∈ shellBall x₀ l := fun q => by
    change q ∈ (Λ'.attach.filter fun x => x.1 ∈ shellBall x₀ l) ×ˢ (Finset.univ : Finset (Fin M)) ↔ _
    rw [Finset.mem_product, Finset.mem_filter]
    simp
  -- the norm event
  set bn : ℝ := cutBound (CD (D' / 80)) n M with hbn
  set Nm : Set Ω := {ω | ∀ x y : Λ', matOpNorm (block (H' ω) x y) ≤ bn} with hNm
  have hNmP : P Nmᶜ ≤ ENNReal.ofReal (J ^ (-D')) := by
    have h1 := hblocks cstar hc0 hc12 c hc hdeg M (by omega) Ω mΩ P ℱ W hW (D' / 80) (by positivity) n Λ'
      (by omega) (by
        obtain ⟨a, ha, -⟩ := hΛ'
        exact ⟨a, ha⟩) t ht1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : J ^ (80 : ℝ) ≤ n := Nat.le_ceil _
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h2 (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul hJ0.le]
    congr 1
    ring
  have hbnK : (K : ℝ) ^ 2 * |bn| ≤ J ^ νe := cutBound_le hJ2 hlog (by omega) (sq_nonneg _) hYJ
  have hblockW : ∀ ω ∈ Nm, ∀ (U V : Finset Site) (hU : U ⊆ Λ') (hV : V ⊆ Λ'), U.card ≤ K → V.card ≤ K →
      ∀ u : V × Fin M → ℂ, ∑ q, ‖((H' ω).submatrix (emb U hU) (emb V hV) *ᵥ u) q‖ ^ 2 ≤
        (J ^ νe) ^ 2 * ∑ q, ‖u q‖ ^ 2 := by
    intro ω hω U V hU hV hUc hVc u
    refine (sum_norm_sq_le_of_blocks _ (abs_nonneg bn) (fun x y => ?_) u).trans ?_
    · exact (hω ⟨x.1, hU x.2⟩ ⟨y.1, hV y.2⟩).trans (le_abs_self _)
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Fintype.card_coe, Fintype.card_coe]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hbnK
      rw [sq]
      exact mul_le_mul (by exact_mod_cast hUc) (by exact_mod_cast hVc) (Nat.cast_nonneg _) hKR
  -- the exterior event
  set z : ℂ := scalarShift J E with hz
  have hE3 : |E| ≤ 3 := abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hzim : 0 < z.im := (QD.Lib.DirectionsCore.shift_facts hJ0 hlog hE3).1
  set Ex : Set Ω := {ω | (∀ 𝒜 : Finset Site, 𝒜 ⊆ shellSet x₀ (l + 1) → 𝒜.Nonempty →
      ((𝒜.card : ℝ) - 1 / 8) * M ≤ eigCountAtLeast (matImPart (matCompress (Ge ω) 𝒜 𝒜)) (J ^ (-νe))) ∧
    matOpNorm (matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) ≤ J ^ (3 * νe)} with hEx
  have hExP : P Exᶜ ≤ ENNReal.ofReal (C₁ * J ^ (-D')) :=
    Hx' M hM1 c hc hdeg Ω mΩ P ℱ W hW j hj E hE x₀ Λ' hΛ'
  -- the hopping between two shells
  set S : Finset ((Λ' × Fin M) × (Λ' × Fin M)) := Finset.univ.filter fun q => q.1 ∈ 𝓑 ∨ q.2 ∈ 𝓑 with hS
  have hSsymm : ∀ q r, (q, r) ∈ S → (r, q) ∈ S := fun q r h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.symm⟩
  have hrows : ∀ k ≤ l, shellSet x₀ (k + 1) ⊆ Λ' := fun k hk => hsub _ (by omega)
  have hcols : ∀ k ≤ l, shellSet x₀ k ⊆ Λ' := fun k hk => hsub _ (by omega)
  have hKc : ∀ k ≤ l + 1, (shellSet x₀ k).card ≤ K := fun k hk => card_shellSet_le x₀ hk
  set Kset : ∀ k : ℕ, Finset (shellSet x₀ k) → Finset (shellSet x₀ (k + 1) × Fin M) := fun k A =>
    Finset.univ.filter fun r => ∃ x ∈ A, Site.norm1 (r.1.1 - x.1) = 1 with hKset
  have hrays : ∀ (k : ℕ) (A : Finset (shellSet x₀ k)), A.Nonempty →
      ∃ Ap : Finset Site, Ap ⊆ shellSet x₀ (k + 1) ∧ A.card + 1 ≤ Ap.card ∧
        ∀ y ∈ Ap, ∃ x ∈ A, Site.norm1 (y - x.1) = 1 := by
    intro k A hA
    have h1 := (hRays x₀).2.2 k (A.image Subtype.val) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact y.2) (hA.image _)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
    refine ⟨_, Finset.filter_subset _ _, h1, fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.1 hy).2
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    exact ⟨x', hx', hxy⟩
  have hshell : ∀ k (hk : k ≤ l) (C : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ →
        Matrix (shellSet x₀ (k + 1) × Fin M) (shellSet x₀ (k + 1) × Fin M) ℂ), Measurable C →
      (∀ A B, C (QD.Lib.Resample.mixSet S A B) = C B) → ∀ Q : Ω → Prop,
      (∀ ω, Q ω → (C (H' ω)).PosSemidef ∧ ∀ A : Finset (shellSet x₀ k), A.Nonempty →
        HasFrame (C (H' ω)) (Kset k A) (A.card * M + (3 * M + 3) / 4) (J ^ (-νe))) →
      ∃ Bad : Set Ω, P Bad ≤ ENNReal.ofReal (N0 * J ^ (-D')) ∧
        ∀ ω ∉ Bad, Q ω → ω ∈ Nm → matOpNorm (C (H' ω)) ≤ J ^ (3 * νe) →
          ∀ u : shellSet x₀ k × Fin M → ℂ, ∑ q, ‖u q‖ ^ 2 = 1 →
            J ^ (-(2 * ν5)) ≤ qf (C (H' ω)) (hoppingBlock (H' ω) x₀ k *ᵥ u) := by
    intro k hk C hCm hCS Q hQ
    have hab : ∀ r q, emb _ (hrows k hk) r ≠ emb _ (hcols k hk) q := by
      intro r q e
      have h1 : r.1.1 = q.1.1 := congrArg (fun z : Λ' × Fin M => (z.1 : Site)) e
      exact ne_of_mem_shellSet r.1.2 q.1.2 h1
    have hSab : ∀ r q, (emb _ (hrows k hk) r, emb _ (hcols k hk) q) ∈ S := fun r q =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ((h𝓑 _).2 (shellSet_subset_shellBall x₀ hk q.1.2))⟩
    have hadj : ∀ A, ∀ r ∈ Kset k A, ∃ x ∈ A, ∀ o,
        cstar / (2 * M) ≤ sd (emb _ (hrows k hk) r) (emb _ (hcols k hk) (x, o)) ^ 2 := by
      intro A r hr
      obtain ⟨x, hx, hxr⟩ := (Finset.mem_filter.1 hr).2
      refine ⟨x, hx, fun o => ?_⟩
      have hw : cstar ≤ walkMatrix c Λ' ⟨r.1.1, hrows k hk r.1.2⟩ ⟨x.1, hcols k hk x.2⟩ :=
        QD.Lib.CubeLaw.le_walk_of_adj hc0.le c hc hdeg (adj_of_norm1 hxr)
      have h1 : (1 / 2) * cstar ≤ (t : ℝ) * walkMatrix c Λ' ⟨r.1.1, hrows k hk r.1.2⟩ ⟨x.1, hcols k hk x.2⟩ := by
        rw [htR]
        exact mul_le_mul htime.1 hw hc0.le (by linarith [htime.1])
      change cstar / (2 * M) ≤ √((t : ℝ) * walkMatrix c Λ' ⟨r.1.1, hrows k hk r.1.2⟩
        ⟨x.1, hcols k hk x.2⟩ / M) ^ 2
      rw [Real.sq_sqrt (div_nonneg (le_trans (by positivity) h1) hMpos.le)]
      have e : cstar / (2 * M) = (1 / 2) * cstar / M := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1 hMpos.le
    have hσ : Fintype.card (shellSet x₀ k) ≤ K := by
      rw [Fintype.card_coe]
      exact hKc k (by omega)
    obtain ⟨Bad, hBadP, hBad⟩ := shell_lemma hGB H' hH'm sd hH'law (hembi _ (hrows k hk)) (hembi _ (hcols k hk)) hab
      hSsymm hSab hCm hCS (ν₀ := ν0) (ν₅ := ν5) (D' := D') (K := K) hJ1 hνe hνe0 hladder (by omega) hD hc0 hXJ hσ
      (Kset k) hadj Q hQ
    refine ⟨Bad, hBadP, fun ω hω hQω hNω hCω u hu => ?_⟩
    rw [hoppingBlock, hcomp (H' ω) _ _ (hrows k hk) (hcols k hk)]
    exact hBad ω hω hQω hCω (hblockW ω hNω _ _ (hrows k hk) (hcols k hk) (hKc _ (by omega)) (hKc _ (by omega))) u hu
  -- the identity form on every shell
  have hone : ∀ k : Fin (l + 1), ∃ Bad : Set Ω, P Bad ≤ ENNReal.ofReal (N0 * J ^ (-D')) ∧
      ∀ ω ∉ Bad, ω ∈ Nm → ∀ u : shellSet x₀ (k : ℕ) × Fin M → ℂ, ∑ q, ‖u q‖ ^ 2 = 1 →
        J ^ (-(2 * ν5)) ≤ ∑ q, ‖(hoppingBlock (H' ω) x₀ k *ᵥ u) q‖ ^ 2 := by
    intro k
    have hk : (k : ℕ) ≤ l := Nat.le_of_lt_succ k.2
    obtain ⟨Bad, hBadP, hBad⟩ := hshell k hk (fun _ => 1) measurable_const (fun _ _ => rfl) (fun _ => True)
      (fun ω _ => ⟨Matrix.PosSemidef.one, fun A hA => by
        obtain ⟨Ap, hAp, hcard, hApadj⟩ := hrays k A hA
        have hcardK : Ap.card * M ≤ (Kset k A).card := by
          have h1 : (Finset.univ : Finset (Ap × Fin M)).card ≤ (Kset k A).card := by
            refine Finset.card_le_card_of_injOn (fun q => (⟨q.1.1, hAp q.1.2⟩, q.2)) (fun q _ => ?_)
              (fun q _ q' _ e => ?_)
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hApadj _ q.1.2⟩
            · have h2 := Prod.mk.inj e
              exact Prod.ext (Subtype.ext (congrArg (fun z : shellSet x₀ (k + 1) => (z : Site)) h2.1)) h2.2
          rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h1
        have h2 : A.card * M + (3 * M + 3) / 4 ≤ (Kset k A).card := by
          have h3 : (A.card + 1) * M ≤ Ap.card * M := Nat.mul_le_mul_right _ hcard
          rw [add_mul, one_mul] at h3
          omega
        refine hasFrame_one h2 ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith)⟩)
    refine ⟨Bad, hBadP, fun ω hω hNω u hu => ?_⟩
    have h1 : matOpNorm (1 : Matrix (shellSet x₀ (k + 1) × Fin M) (shellSet x₀ (k + 1) × Fin M) ℂ) ≤
        J ^ (3 * νe) := by
      refine matOpNorm_le_of_sq _ (Real.rpow_nonneg hJ0.le _) fun u => ?_
      rw [Matrix.one_mulVec]
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (one_le_pow₀ (Real.one_le_rpow hJ1 (by linarith)))
    have h2 := hBad ω hω trivial hNω h1 u hu
    rwa [qf_one] at h2
  -- the exterior form on the last shell
  have h𝓑c : ∀ q : shellSet x₀ (l + 1) × Fin M, emb _ (hrows l le_rfl) q ∈ 𝓑ᶜ := fun q =>
    Finset.mem_compl.2 fun h => notMem_shellBall_of_mem_shellSet q.1.2 ((h𝓑 _).1 h)
  set e : shellSet x₀ (l + 1) × Fin M → (𝓑ᶜ : Finset (Λ' × Fin M)) := fun q => ⟨_, h𝓑c q⟩ with he
  set C : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ →
      Matrix (shellSet x₀ (l + 1) × Fin M) (shellSet x₀ (l + 1) × Fin M) ℂ := extForm z 𝓑 e with hC
  have hGe : ∀ ω, matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1)) =
      (deletedResolvent (H' ω) z 𝓑).submatrix e e := fun ω =>
    matCompress_extension 𝓑 (deletedResolvent (H' ω) z 𝓑) (Ge ω) rfl e fun q => ⟨rfl, rfl⟩
  have hCGe : ∀ ω, C (H' ω) = matImPart (matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) := by
    intro ω
    rw [hGe ω]
    rfl
  have hCpos : ∀ ω, (C (H' ω)).PosSemidef := fun ω => posSemidef_extForm hzim 𝓑 e (hH'h ω)
  obtain ⟨BadIm, hBadImP, hBadIm⟩ := hshell l le_rfl C (measurable_extForm z 𝓑 e)
    (fun A B => extForm_mixSet z 𝓑 e (fun _ _ h => (Finset.mem_filter.1 h).2) A B) (fun ω => ω ∈ Ex) (fun ω hω => by
      refine ⟨hCpos ω, fun A hA => ?_⟩
      obtain ⟨Ap, hAp, hcard, hApadj⟩ := hrays l A hA
      set ι : Ap × Fin M → shellSet x₀ (l + 1) × Fin M := fun q => (⟨q.1.1, hAp q.1.2⟩, q.2) with hι
      have hιi : Function.Injective ι := fun q q' h => by
        have h2 := Prod.mk.inj h
        exact Prod.ext (Subtype.ext (congrArg (fun z : shellSet x₀ (l + 1) => (z : Site)) h2.1)) h2.2
      have hcomp2 : (C (H' ω)).submatrix ι ι = matImPart (matCompress (Ge ω) Ap Ap) := by
        rw [hCGe ω]
        rfl
      have hApne : Ap.Nonempty := Finset.card_pos.1 (by omega)
      have hcount := hω.1 Ap hAp hApne
      have hn' : A.card * M + (3 * M + 3) / 4 ≤ eigCountAtLeast ((C (H' ω)).submatrix ι ι) (J ^ (-νe)) := by
        rw [hcomp2]
        have h4 : (((3 * M + 3) / 4 : ℕ) : ℝ) * 4 ≤ 3 * M + 3 := by
          exact_mod_cast Nat.div_mul_le_self (3 * M + 3) 4
        have h6 : (6 : ℝ) ≤ M := by exact_mod_cast hM6
        have h7 : (A.card : ℝ) + 1 ≤ Ap.card := by exact_mod_cast hcard
        have h8 := mul_le_mul_of_nonneg_right h7 hMpos.le
        have h9 : ((A.card * M + (3 * M + 3) / 4 : ℕ) : ℝ) ≤ ((Ap.card : ℝ) - 1 / 8) * M := by
          rw [Nat.cast_add, Nat.cast_mul]
          linarith
        exact_mod_cast h9.trans hcount
      obtain ⟨F, dv, hF, hFK, hFC, hdv⟩ := hasFrame_of_count (C (H' ω)) hιi
        ((hCpos ω).submatrix ι).isHermitian hn'
      refine ⟨F, dv, hF, fun r hr => hFK r fun h => hr ?_, hFC, hdv⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hApadj _ q.1.2⟩)
  -- the union
  choose Bad hBadP hBad using hone
  have hfail : {ω | ¬ ((∀ k ≤ l, J ^ (-ν5) ≤ leastSingularValue (hoppingBlock (H' ω) x₀ k)) ∧
        ((hoppingBlock (H' ω) x₀ l)ᴴ * matImPart (matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) *
            hoppingBlock (H' ω) x₀ l - ((J ^ (-(2 * ν5)) : ℝ) : ℂ) • 1).PosSemidef ∧
        matOpNorm (matCompress (cubeToMat (H' ω)) (shellBall x₀ l) (shellBall x₀ l)) ≤ J ^ νe ∧
        ∀ k ≤ l, ∀ u : shellSet x₀ k × Fin M → ℂ,
          vecNorm2 (hoppingBlock (H' ω) x₀ k *ᵥ u) ≤ J ^ νe * vecNorm2 u)} ⊆
      Exᶜ ∪ Nmᶜ ∪ (⋃ k ∈ (Finset.univ : Finset (Fin (l + 1))), Bad k) ∪ BadIm := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hcon
    obtain ⟨⟨⟨hXω, hNω⟩, hBω⟩, hIω⟩ := hcon
    refine hω ⟨fun k hk => ?_, ?_, ?_, fun k hk u => ?_⟩
    · have hne : Nonempty {u : shellSet x₀ k × Fin M → ℂ // vecNorm2 u = 1} := by
        obtain ⟨x, hx⟩ := shellSet_nonempty x₀ k
        have hM0 : 0 < M := by omega
        refine ⟨⟨Pi.single (⟨x, hx⟩, ⟨0, hM0⟩) 1, ?_⟩⟩
        rw [vecNorm2, Finset.sum_eq_single (⟨x, hx⟩, (⟨0, hM0⟩ : Fin M))]
        · simp
        · intro q _ hq
          simp [hq]
        · exact fun h => absurd (Finset.mem_univ _) h
      refine le_ciInf fun u => ?_
      have hu : ∑ q, ‖u.1 q‖ ^ 2 = 1 := Real.sqrt_eq_one.1 u.2
      have h1 := hBad ⟨k, by omega⟩ ω (fun h => hBω (Set.mem_biUnion (Finset.mem_univ _) h)) hNω u.1 hu
      have e2 : J ^ (-ν5) = √(J ^ (-(2 * ν5))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJ0.le]
        congr 1
        ring
      rw [e2, vecNorm2]
      exact Real.sqrt_le_sqrt h1
    · rw [← hCGe ω]
      refine posSemidef_of_unit (hCpos ω) _ _ fun u hu => ?_
      refine hBadIm ω hIω hXω hNω ?_ u hu
      rw [hCGe ω]
      exact (QD.Lib.MatImPart.norm_matImPart_le _).trans hXω.2
    · rw [hcomp (H' ω) _ _ hsubB hsubB]
      have hBc : (shellBall x₀ l).card ≤ K := card_shellBall_le x₀ l
      exact matOpNorm_le_of_sq _ (Real.rpow_nonneg hJ0.le _)
        (hblockW ω hNω _ _ hsubB hsubB hBc hBc)
    · have h1 := hblockW ω hNω _ _ (hrows k hk) (hcols k hk) (hKc _ (by omega)) (hKc _ (by omega)) u
      rw [hoppingBlock, hcomp (H' ω) _ _ (hrows k hk) (hcols k hk), vecNorm2, vecNorm2]
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hJ0.le _)]
  have hJD : 0 ≤ J ^ (-D') := Real.rpow_nonneg hJ0.le _
  have hN00 : 0 ≤ N0 * J ^ (-D') := mul_nonneg (by positivity) hJD
  have hC1 : 0 ≤ max C₁ 0 * J ^ (-D') := mul_nonneg (le_max_right _ _) hJD
  have hExP' : P Exᶜ ≤ ENNReal.ofReal (max C₁ 0 * J ^ (-D')) :=
    hExP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hJD))
  have hU : P (⋃ k ∈ (Finset.univ : Finset (Fin (l + 1))), Bad k) ≤
      ENNReal.ofReal (((l : ℝ) + 1) * (N0 * J ^ (-D'))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hBadP k).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add_one]
  refine (measure_mono hfail).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hExP' hNmP)) hU)) hBadImP).trans ?_))
  have hl : 0 ≤ ((l : ℝ) + 1) * (N0 * J ^ (-D')) := mul_nonneg (by positivity) hN00
  rw [← ENNReal.ofReal_add hC1 hJD, ← ENNReal.ofReal_add (add_nonneg hC1 hJD) hl,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hC1 hJD) hl) hN00]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end QD.M14Hopping
