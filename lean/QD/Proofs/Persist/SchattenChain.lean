module

public import QD.Proofs.Persist.SchattenTail
public import QD.Proofs.Persist.SchattenLin
public import QD.Proofs.Persist.PieceGen
public import QD.Proofs.Persist.PieceIto
public import QD.Proofs.Persist.Version
public import QD.Proofs.Persist.TestIto
public import QD.Lib.Lattice

/-!
# Persistence: the Schatten test on one piece, from the input to the tail bound

Proposition 8.11 ("For the Schatten test this holds by the integrated form of (6.23)") and
  (Step 4). The chain `piece_ito` → `form_of_version` → `test_ito` for the vector test `schMap(ori G, w)`,
`w = (S Im g_{s₀})^{1/2}` a parameter known at `a` (linear in `G`: its drift is `schMap(ori 𝒲, w)` and its noise
`schMap(ori G'_ι, w)`), then `QD.Persist.schatten_tail` (Lemma 6.7 (iii)) for the matrix process
`Z_t = schMap(ori G_t, 1_{a ≤ t} w)`. The result is `QD.Persist.ChainBound` for the Schatten test of Lemma 8.18,
`Φ(Z) = ‖P_l W^{1/2} Z^{[k]} W^{1/2} P_r‖²_{2q}`, with the drift condition `DΦ[ori 𝒲] + C q max(…) ≤ Ξ (c_f r + e)` (the
forcing with the constant `C` of Lemma 6.7) and the bracket condition `∑ (DΦ[ori G'_ι])² ≤ Ξ² v`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

/-- A function interval integrable up to the live times, cut off outside them, is interval integrable everywhere. -/
lemma intervalIntegrable_live {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E} {a b : ℝ≥0} (ha0 : 0 < a)
    {τ : WithTop ℝ≥0}
    (hf : ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ τ → IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume a t)
    (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ τ}.indicator f s.toNNReal)
      volume a t := by
  by_cases hlive : a ≤ b ∧ (a : WithTop ℝ≥0) ≤ τ
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right τ b))
    have hTb : T ≤ b := WithTop.coe_le_coe.1 (hT ▸ min_le_right _ _)
    have hTτ : (T : WithTop ℝ≥0) ≤ τ := hT ▸ min_le_left _ _
    have haT : a ≤ T := WithTop.coe_le_coe.1 (hT ▸ le_min hlive.2 (WithTop.coe_le_coe.2 hlive.1))
    have hmem : ∀ s : ℝ, s.toNNReal ∈ {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ τ} ↔ s ∈ Icc (a : ℝ) T := by
      intro s
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hs0 : 0 ≤ s := by
          by_contra hneg
          push Not at hneg
          rw [Real.toNNReal_of_nonpos hneg.le] at h1
          exact lt_irrefl _ (ha0.trans_le h1)
        have h4 : s.toNNReal ≤ T := WithTop.coe_le_coe.1 (hT ▸ le_min h3 (WithTop.coe_le_coe.2 h2))
        refine ⟨?_, ?_⟩
        · rw [← Real.coe_toNNReal _ hs0]; exact NNReal.coe_le_coe.2 h1
        · rw [← Real.coe_toNNReal _ hs0]; exact NNReal.coe_le_coe.2 h4
      · rintro ⟨h1, h2⟩
        have hs0 : 0 ≤ s := a.2.trans h1
        have h1' : a ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact h1
        have h2' : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact h2
        exact ⟨h1', h2'.trans hTb, (WithTop.coe_le_coe.2 h2').trans hTτ⟩
    have hf' : IntegrableOn (fun s : ℝ => f s.toNNReal) (Icc (a : ℝ) T) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc (ha := enorm_ne_top)]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.2 haT)).1 (hf T haT hTb hTτ)
    have e : (fun s : ℝ => {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ τ}.indicator f s.toNNReal) =
        (Icc (a : ℝ) T).indicator (fun s => f s.toNNReal) := by
      funext s
      by_cases hs : s ∈ Icc (a : ℝ) T
      · rw [indicator_of_mem hs, indicator_of_mem ((hmem s).2 hs)]
      · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs ((hmem s).1 h))]
    rw [e]
    exact ((integrable_indicator_iff measurableSet_Icc).2 hf').intervalIntegrable
  · have e : (fun s : ℝ => {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ τ}.indicator f s.toNNReal) = fun _ => 0 := by
      funext s
      exact indicator_of_notMem (fun h => hlive ⟨h.1.trans h.2.1, (WithTop.coe_le_coe.2 h.1).trans h.2.2⟩) _
    rw [e]
    exact intervalIntegrable_const

/-- **The Schatten test on one piece**: the chain from Lemma 6.1 to the tail bound, with the forcing constant `C`
of Lemma 6.7. -/
theorem schatten_chain (hS2 : QD.M2Schatten.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ qpol : ℕ, 1 ≤ qpol → ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ},
    ∀ {cstar : ℝ}, 0 < cstar → cstar ≤ 1 / 12 → ∀ {a₀ b₀ : ℝ}, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
    ∀ {n : ℕ}, IsCubeOfSide Λ n → ∀ {c : Cond}, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → 1 ≤ M →
    ∀ {z : ℂ}, z.re ∈ Set.Icc a₀ b₀ → 0 ≤ z.im → z.im ≤ 1 →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ {a b : ℝ≥0}, 0 < a → a ≤ b → (b : ℝ) ≤ 1 →
    ∀ {g₀ : Ω → Λ → ℂ}, Measurable[ℱ a] g₀ →
    ∀ (k : Fin 3 → ℕ) (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool)
      {ξ r e v : ℝ → ℝ} {cf V x : ℝ} {cn : Ω → ℝ}, Measurable[ℱ a] cn → (∀ ω, 0 < cn ω) →
      (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) → (∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) → ContinuousOn r (Icc (a : ℝ) b) →
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) →
      0 ≤ cf → IntervalIntegrable e volume a b →
      IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V → 0 < V →
      0 < x → 16 * V ≤ x ^ 2 → ∀ {A : Set Ω}, MeasurableSet[ℱ a] A →
    let S := walkMatrix c Λ
    let Φ : (Λ → ℂ) → ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun g Z =>
      schattenNorm (2 * qpol) (Pl * M4.weightedDisplaced S g (fun _ => 1) k (Matrix.of Z) * Pr) ^ 2
    let Bn : (Λ → ℂ) → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → CubeDirection Λ M →
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun g s G ι =>
      Pl * M4.weightedDisplaced S g (fun _ => 1) k
        (if adj then (resolventNoise S s G ι)ᴴ else resolventNoise S s G ι) * Pr
    ChainBound P ℱ W S z a b A (ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))))
      (fun G ω => Φ (g₀ ω) (Matrix.of.symm (if adj then Gᴴ else G)))
      (fun t ω => cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
        2 * x * (cn ω * ξ t))
      (fun s ω G => fderiv ℝ (Φ (g₀ ω)) (Matrix.of.symm (if adj then Gᴴ else G))
          (Matrix.of.symm (if adj then (resolventDrift S s G)ᴴ else resolventDrift S s G)) +
          C * qpol * max (schattenNorm qpol (∑ ι, (Bn (g₀ ω) s G ι)ᴴ * Bn (g₀ ω) s G ι))
            (schattenNorm qpol (∑ ι, Bn (g₀ ω) s G ι * (Bn (g₀ ω) s G ι)ᴴ)) ≤ cn ω * ξ s * (cf * r s + e s))
      (fun s ω G => ∑ ι, fderiv ℝ (Φ (g₀ ω)) (Matrix.of.symm (if adj then Gᴴ else G))
          (Matrix.of.symm (if adj then (resolventNoise S s G ι)ᴴ else resolventNoise S s G ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) := by
  obtain ⟨C, hC, htail⟩ := schatten_tail hS2 hMax hEx
  refine ⟨C, hC, ?_⟩
  intro qpol hq Λ M cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀ n hcube c hc hdeg hM z hzre hzim hzim1 Ω mΩ P ℱ W hW a b ha0 hab hb1
    g₀ hg₀ k Pl Pr adj ξ r e v cf V x cn hcn hcn0 hξ0 hr0 hr hrate hcf he hv hv0 hV hV0 hx0 hx A hA S Φ Bn σ hσ Hs
    gp hHs hHerm hlive hDr hVa
  let E := (Λ × Fin M) → (Λ × Fin M) → ℂ
  let F : E → ℝ := QD.M2Schatten.sqSchatten qpol
  -- the squared Schatten norm is differentiable (Lemma 6.7 (i))
  have hFd : ∀ Y : E, DifferentiableAt ℝ F Y := by
    obtain ⟨C', -, h'⟩ := hS2
    intro Y
    obtain ⟨L', -, hL', -⟩ := (h' qpol hq (Λ × Fin M) (Λ × Fin M)).1 Y
    exact hL'.differentiableAt
  -- the test is `F ∘ schLin`, so its derivative is that of `F` along `schLin`
  have hΦ : ∀ (g : Λ → ℂ) (Y V : E), fderiv ℝ (Φ g) Y V =
      fderiv ℝ F (schLin Pl Pr k (sqrtW S g) Y) (schLin Pl Pr k (sqrtW S g) V) := by
    intro g Y V
    have e : Φ g = F ∘ schLin Pl Pr k (sqrtW S g) := schatten_eq_sqSchatten Pl Pr S g k qpol
    rw [e, fderiv_comp Y (hFd _) (schLin Pl Pr k (sqrtW S g)).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  have hΦv : ∀ (g : Λ → ℂ) (Y : E), Φ g Y = F (schLin Pl Pr k (sqrtW S g) Y) := by
    intro g Y
    have e : Φ g = F ∘ schLin Pl Pr k (sqrtW S g) := schatten_eq_sqSchatten Pl Pr S g k qpol
    rw [e]
    rfl
  have hBn : ∀ (g : Λ → ℂ) s G ι, Bn g s G ι =
      Matrix.of (schLin Pl Pr k (sqrtW S g) (oriL adj (resolventNoise S s G ι))) := by
    intro g s G ι
    rw [oriL_apply]
    exact weightedDisplaced_eq_schMap Pl Pr S g k _
  -- the chain for the increment input
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨H₀, g₀v, hH₀, hg₀v, heq, NG, hNG, hform⟩ :=
    piece_ito hM2 hc0 hc1 ha₀ hab₀ hb₀ hcube hc hdeg hM hzre hzim hzim1 hW hab hb1 hσ hHs hHerm (gp := gp) hlive
  let Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
    Hs ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι
  let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hp t ω) S t z (gp t ω)
  let Gv : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z (g₀v t ω)
  let live : ℝ≥0 → Ω → Prop := fun t ω => a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω
  have hGv : ∀ᵐ ω ∂P, ∀ t, live t ω → Gv t ω = G t ω := by
    filter_upwards [heq] with ω hω t ht
    obtain ⟨h1, h2⟩ := hω t ht
    simp only [Gv, h1, h2]
    rfl
  have hformv := form_of_version hGv hform
  let w : Ω → Λ → ℂ := fun ω => sqrtW S (g₀ ω)
  have hw : @StronglyMeasurable _ _ _ (ℱ a) w := ((continuous_sqrtW S).measurable.comp hg₀).stronglyMeasurable
  obtain ⟨N, hN, hX⟩ := test_ito hIto hWc ha0 hσ hH₀ hg₀v adj (b := b) isOpen_univ
    (contDiff_schMap Pl Pr k).contDiffOn hw hNG hformv (Filter.Eventually.of_forall fun _ _ _ => Set.mem_univ _)
  have hNa : ∀ᵐ ω ∂P, N a ω = 0 :=
    itoIntegral_eq_zero_at hEx hWc hN fun i s ω hs => indicator_of_notMem (fun h => (not_le.2 hs) h.1) _
  -- the matrix process, its drift and its noise
  let Z : ℝ≥0 → Ω → E := fun t ω => schMap Pl Pr k (oriL adj (Gv t ω), if a ≤ t then w ω else 0)
  let DZ : ℝ≥0 → Ω → E := fun s ω => {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ σ ω}.indicator
    (fun u => schMap Pl Pr k (oriL adj (resolventDrift S u (Gv u ω)), w ω)) s
  let B : CubeDirection Λ M → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι s ω =>
    Matrix.of ({ω' | live s ω'}.indicator
      (fun ω' => fderiv ℝ (schMap Pl Pr k) (oriL adj (Gv s ω'), w ω') (oriL adj (resolventNoise S s (Gv s ω') ι), 0)) ω)
  have hZ : IsStronglyProgressive ℱ Z := by
    intro i
    have h1 := isStronglyProgressive_oriL hH₀ hg₀v adj S z i
    have h2 := isStronglyProgressive_param (ℱ := ℱ) (s₀ := a) hw i
    exact (contDiff_schMap Pl Pr k (n := 0)).continuous.comp_stronglyMeasurable (h1.prodMk h2)
  have hN' : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (fun i t ω => (B i t ω : E)) N := hN
  have hDZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume a t := by
    filter_upwards [hformv] with ω hω t
    refine intervalIntegrable_live ha0 (fun T h1 h2 h3 => ?_) t
    have hi := (hω T ⟨h1, h2, h3⟩).1
    let Lc : E →L[ℝ] E := (schLin Pl Pr k (w ω)).comp (oriE adj)
    have e : (fun s : ℝ => schMap Pl Pr k (oriL adj (resolventDrift S s.toNNReal (Gv s.toNNReal ω)), w ω)) =
        fun s : ℝ => Lc (Matrix.of.symm (resolventDrift S s.toNNReal (Gv s.toNNReal ω))) := by
      funext s
      simp only [Lc, ContinuousLinearMap.comp_apply, schLin_apply]
      rw [oriE_apply, Equiv.apply_symm_apply]
    rw [e]
    exact ⟨Lc.integrable_comp hi.1, Lc.integrable_comp hi.2⟩
  -- the value, the drift and the noise at the live times
  have hZv : ∀ ω t, live t ω → Gv t ω = G t ω →
      Z t ω = schLin Pl Pr k (w ω) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω)) := by
    intro ω t ht hG
    simp only [Z, ht.1, ↓reduceIte, schLin_apply, hG, oriL_apply]
  have hDZv : ∀ ω s, live s ω → Gv s ω = G s ω →
      DZ s ω = schLin Pl Pr k (w ω) (Matrix.of.symm (if adj then (resolventDrift S s (G s ω))ᴴ else
        resolventDrift S s (G s ω))) := by
    intro ω s hs hG
    have e : DZ s ω = schMap Pl Pr k (oriL adj (resolventDrift S s (Gv s ω)), w ω) :=
      indicator_of_mem (show s ∈ {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ σ ω} from hs) _
    rw [e, hG, schLin_apply, oriL_apply]
  have hBv : ∀ ω s ι, live s ω → Gv s ω = G s ω → B ι s ω = Bn (g₀ ω) s (G s ω) ι := by
    intro ω s ι hs hG
    rw [hBn]
    simp only [B, indicator_of_mem (show ω ∈ {ω' | live s ω'} from hs), fderiv_schMap, hG, schLin_apply]
    rfl
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ σ ω →
      Z t ω = Z a ω + (N t ω - N a ω) + timeIntegral (fun s => DZ s ω) a t := by
    filter_upwards [hX, hNa] with ω hXω hNaω t h1 h2 h3
    have ht : live t ω := ⟨h1, h2, h3⟩
    have h := hXω t ht
    have hZt : Z t ω = schMap Pl Pr k (oriL adj (Gv t ω), w ω) := by simp only [Z, h1, ↓reduceIte]
    have hZa : Z a ω = schMap Pl Pr k (oriL adj (Gv a ω), w ω) := by simp only [Z, le_refl, ↓reduceIte]
    rw [hZt, hZa, hNaω, sub_zero]
    refine h.trans ?_
    congr 1
    unfold timeIntegral
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hs
    have hs0 : (0 : ℝ) ≤ s := a.2.trans hs.1
    have hl1 : a ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.1
    have hl2 : s.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.2
    have hl : live s.toNNReal ω := ⟨hl1, hl2.trans h2, (WithTop.coe_le_coe.2 hl2).trans h3⟩
    simp only [fderiv_schMap, fderiv_fderiv_schMap, Finset.sum_const_zero, smul_zero, add_zero, DZ]
    exact (indicator_of_mem (show s.toNNReal ∈ {u : ℝ≥0 | a ≤ u ∧ u ≤ b ∧ (u : WithTop ℝ≥0) ≤ σ ω} from hl)
      (fun u => schMap Pl Pr k (oriL adj (resolventDrift S u (Gv u ω)), w ω))).symm
  have hDle : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      fderiv ℝ F (Z s ω) (DZ s ω) + C * qpol * max (schattenNorm qpol (∑ i, (B i s ω)ᴴ * B i s ω))
        (schattenNorm qpol (∑ i, B i s ω * (B i s ω)ᴴ)) ≤ cn ω * ξ s * (cf * r s + e s) := by
    filter_upwards [hGv, hDr] with ω hG hd s h1 h2 h3
    have hs : live s ω := ⟨h1.le, h2.le, h3.le⟩
    have hd' := hd s h1 h2 h3
    rw [hΦ] at hd'
    rw [hZv ω s hs (hG s hs), hDZv ω s hs (hG s hs)]
    simp only [hBv ω s _ hs (hG s hs)]
    exact hd'
  have hvar : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      ∑ i, fderiv ℝ F (Z s ω) (B i s ω : E) ^ 2 ≤ (cn ω * ξ s) ^ 2 * v s := by
    filter_upwards [hGv, hVa] with ω hG hd s h1 h2 h3
    have hs : live s ω := ⟨h1, h2, h3.le⟩
    have hd' := hd s h1 h2 h3
    simp only [hΦ] at hd'
    rw [hZv ω s hs (hG s hs)]
    refine le_trans (le_of_eq ?_) hd'
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hBv ω s ι hs (hG s hs), hBn, oriL_apply]
    rfl
  have key := htail qpol hq hWc hσ hab hZ hN' hDZ hdec hcn hcn0 hξ0 hr0 hr hrate hcf he hDle hv hv0 hV hV0 hvar hx0 hx hA
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [hGv] with ω hG
  rintro ⟨hωA, t, h1, h2, h3, hbad⟩
  refine ⟨hωA, t, h1, h2, h3, ?_⟩
  have ht : live t ω := ⟨h1, h2, h3⟩
  have ha : live a ω := ⟨le_rfl, hab, (WithTop.coe_le_coe.2 h1).trans h3⟩
  have e1 : Φ (g₀ ω) (Matrix.of.symm (if adj then (G a ω)ᴴ else G a ω)) = F (Z a ω) := by
    rw [hΦv, hZv ω a ha (hG a ha)]
  have e2 : Φ (g₀ ω) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω)) = F (Z t ω) := by
    rw [hΦv, hZv ω t ht (hG t ht)]
  have hbad' : Φ (g₀ ω) (Matrix.of.symm (if adj then (G a ω)ᴴ else G a ω)) +
      (cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) + 2 * x * (cn ω * ξ t)) <
      Φ (g₀ ω) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω)) := hbad
  rw [e1, e2] at hbad'
  change F (Z a ω) + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
    2 * x * (cn ω * ξ t) < F (Z t ω)
  linarith

end QD.Persist
