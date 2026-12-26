module

public import QD.Proofs.M8Distances.DispTimes
public import QD.Proofs.M8Distances.DispLeft
public import QD.Proofs.M8Distances.Damping
public import QD.Proofs.M8Distances.CorrEnum
public import QD.Proofs.M8Distances.RightBlock

/-!
# Lemma 13.8, Step 4 at one sample: the displacement errors at `t⁺`

"Starting below `1/4 + o(1)`, the supremum is less than `1/2`, even on an interval shortened by stopping. At the end of a full
doubling of `h̃` still in this range, `η_j ≤ 3τ` and `e^b = (4τ + η_j)/(τ + η_j) ≥ 7/4`. Thus the bound is less than `1/4` even
after the correction."

One sample, one parameter `z_j`, one reached `t ∈ [s₀, s_fin]` with `η_j ≤ 3(1 - t)` (`h̃ ≤ 2h`). `DispCtx` collects: the damping
bound outside the damping event (`δ = 1/100`, `DampAt`), the jump `κ ≤ 1/100` at every correction `c ≤ t` (`JumpAt`), the
initial bound `1/4` at `s₀⁻`, the bounds `1/2` of the earlier right sides (`hU`) and of `t⁻` (`hUt`, off correction times), the
existence of right upper solutions before `t`, and the reachedness of the right sides of `[s₀, t]`.
* `left_doubling`: at the end `c ≤ t` of a full doubling, the left value has errors `≤ 1/5` (`damp_doubling` near `c`,
  `disp_interval_left`).
* `enter_le`: after a correction `c < t` the errors are `≤ 1/4 + κ`.
* `left_fin`: at `s_fin ≤ t` the left value has errors `≤ 3/8` (`damp_interval` on the shortened last interval).
* **`disp_lt_of_ctx`**: the errors at `t⁺` are `< 1/2`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The displacement error in direction `i` at time `t`, input `H`, parameter `z_j`, upper solution `g`. -/
noncomputable def dispErr (S : Matrix Λ Λ ℝ) (E ℓ : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (j : ℕ)
    (g : Λ → ℂ) (i : Fin 3) : ℝ :=
  displacementError (1 - t) (M8.param E ℓ j).im i
    (twoRes (shiftedResolvent H S t (M8.param E ℓ j) g) (shiftedResolvent H S t (M8.param E ℓ j) g)ᴴ)
    (walkKernel S t (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))))

lemma dispErr_nonneg {S : Matrix Λ Λ ℝ} {E ℓ : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {j : ℕ} {g : Λ → ℂ}
    (i : Fin 3) (h : 0 ≤ 1 - t + (M8.param E ℓ j).im) : 0 ≤ dispErr S E ℓ H t j g i := by
  unfold dispErr
  rw [displacementError_eq]
  exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg h _) _) (norm_nonneg _)

/-- The damping bound of (13.21) with `δ = 1/100` at one sample and one parameter. -/
def DampAt (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (RR : ℝ → Prop) (Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (j : ℕ) : Prop :=
  ∀ sa sb, IsCorrectionInterval ℓ ℓin sa sb → ∀ u, sa ≤ u → u < sb → RR u →
    heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) (M8.eta ℓ j) →
    ∀ (i : Fin 3) (ga gu : Λ → ℂ) (ustar : ℝ),
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt sa) S sa (M8.param E ℓ j) ga →
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt u) S u (M8.param E ℓ j) gu →
      (∀ t', sa ≤ t' → t' ≤ u → ∀ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt t') S t' (M8.param E ℓ j) g' →
        ∀ i', dispErr S E ℓ (M8.comparisonPath ℓ ℓin Hh Yt t') t' j g' i' ≤ ustar) →
      dispErr S E ℓ (M8.comparisonPath ℓ ℓin Hh Yt u) u j gu i ≤
        Real.exp (-(101 * ∫ t' in sa..u, heightLength (1 - t') (M8.eta ℓ j) ^ 2)) *
            dispErr S E ℓ (M8.comparisonPath ℓ ℓin Hh Yt sa) sa j ga i +
          (1 - Real.exp (-(101 * ∫ t' in sa..u, heightLength (1 - t') (M8.eta ℓ j) ^ 2))) / 101 * (10 * ustar + 1) +
          1 / 100

/-- The jump `κ` of the displacement errors at the corrections `c ∈ [s₀, t]` (from some upper solution at `c⁻`). -/
def JumpAt (S : Matrix Λ Λ ℝ) (E ℓ ℓin κ : ℝ) (Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j : ℕ) (t : ℝ) :
    Prop :=
  ∀ c, M8.IsCorrectionTime ℓ ℓin c → M8.startTime ℓin ≤ c → c ≤ t →
    heightLength (1 - c) 0 ≤ 2 * heightLength (1 - c) (M8.param E ℓ j).im →
    ∃ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt c) S c (M8.param E ℓ j) g ∧
      ∀ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt c) S c (M8.param E ℓ j) g' → ∀ i,
        dispErr S E ℓ (M8.comparisonPath ℓ ℓin Hh Yt c) c j g' i ≤
          dispErr S E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt c) c j g i + κ

/-- The facts at one sample, one parameter `z_j` and one reached time `t`. -/
structure DispCtx (c : Cond) (E ℓ ℓin κ : ℝ) (Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (RR : ℝ → Prop)
    (j : ℕ) (t : ℝ) : Prop where
  hM : 0 < M
  hc : ∀ x j, 0 ≤ c x j
  hdeg : ∀ x, c.degree x ≤ 1 / 2
  hL : 1 ≤ ℓin
  hLℓ : ℓin ≤ ℓ
  hHc : Continuous Hh
  hHh : ∀ u, (Hh u).IsHermitian
  hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Yt s).IsHermitian
  hs0 : 0 ≤ M8.startTime ℓin
  ht0 : M8.startTime ℓin ≤ t
  htF : t ≤ M8.finTime ℓ
  hF1 : M8.finTime ℓ < 1
  hzim : (M8.param E ℓ j).im = M8.eta ℓ j
  hη0 : 0 < M8.eta ℓ j
  hη3 : M8.eta ℓ j ≤ 3 * (1 - t)
  hκ0 : 0 ≤ κ
  hκ : κ ≤ 1 / 100
  hdamp : DampAt (walkMatrix c Λ) E ℓ ℓin RR Hh Yt j
  hjump : JumpAt (walkMatrix c Λ) E ℓ ℓin κ Hh Yt j t
  hinit : ∀ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt (M8.startTime ℓin)) (walkMatrix c Λ)
    (M8.startTime ℓin) (M8.param E ℓ j) g → ∀ i,
      dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt (M8.startTime ℓin)) (M8.startTime ℓin) j g i ≤ 1 / 4
  hU : ∀ u, M8.startTime ℓin ≤ u → u < t → ∀ g,
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) g → ∀ i,
      dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPath ℓ ℓin Hh Yt u) u j g i ≤ 1 / 2
  hUt : ¬ M8.IsCorrectionTime ℓ ℓin t → ∀ g,
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g → ∀ i,
      dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPath ℓ ℓin Hh Yt t) t j g i ≤ 1 / 2
  hEx : ∀ u, M8.startTime ℓin ≤ u → u < t →
    ∃ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) g
  hRR : ∀ u, M8.startTime ℓin ≤ u → u ≤ t → RR u

namespace DispCtx

variable {c : Cond} {E ℓ ℓin κ : ℝ} {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {RR : ℝ → Prop} {j : ℕ} {t : ℝ}

lemma t_lt_one (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) : t < 1 := X.htF.trans_lt X.hF1

/-- `h̃ ≤ 2h` at every `u ≤ t`. -/
lemma ratio_le (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {u : ℝ} (hu : u ≤ t) :
    heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) (M8.eta ℓ j) :=
  (ratio_iff (by linarith [X.t_lt_one]) X.hη0.le).2 (by linarith [X.hη3])

lemma ratio_le' (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {u : ℝ} (hu : u ≤ t) :
    heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) (M8.param E ℓ j).im := by
  rw [X.hzim]
  exact X.ratio_le hu

lemma err_nonneg (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {u : ℝ} (hu : u ≤ t)
    {g : Λ → ℂ} (i : Fin 3) : 0 ≤ dispErr (walkMatrix c Λ) E ℓ H u j g i :=
  dispErr_nonneg i (by rw [X.hzim]; linarith [X.t_lt_one, X.hη0])

/-- **The end of a full doubling.** -/
lemma left_doubling (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {c₀ c' : ℝ} (hct : c₀ ≤ t)
    (hint : IsCorrectionInterval ℓ ℓin c' c₀) (hd : 1 - c' = 4 * (1 - c₀)) {g : Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) (walkMatrix c Λ) c₀ (M8.param E ℓ j) g) (i : Fin 3) :
    dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) c₀ j g i ≤ 1 / 5 := by
  have ht1 := X.t_lt_one
  have hs0c' : M8.startTime ℓin ≤ c' := QD.Lib.M8Path.startTime_le_of_isCorrectionTime X.hL X.hLℓ hint.1
  have hcc := hint.2.2.1
  have hlt : max c' (c₀ - 2 / 3 * (1 - c₀)) < c₀ := max_lt hcc (by linarith)
  refine disp_interval_left X.hM X.hc X.hdeg (X.hzim ▸ X.hη0) X.hL X.hHc X.hHh X.hY (by linarith [X.hs0])
    (by linarith) i ?_ hg
  filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
  have hu1 : c' < u := (le_max_left _ _).trans_lt hu.1
  have hu2 : c₀ - 2 / 3 * (1 - c₀) < u := (le_max_right _ _).trans_lt hu.1
  have hut : u < t := hu.2.trans_le hct
  obtain ⟨gu, hgu⟩ := X.hEx u (by linarith) hut
  obtain ⟨ga, hga⟩ := X.hEx c' hs0c' (hcc.trans_le hct)
  refine ⟨gu, hgu, ?_⟩
  have hdp := X.hdamp c' c₀ hint u hu1.le hu.2 (X.hRR u (by linarith) hut.le) (X.ratio_le hut.le) i ga gu (1 / 2)
    hga hgu fun t' h1 h2 g' hg' i' => X.hU t' (by linarith) (by linarith) g' hg' i'
  refine hdp.trans (damp_doubling ?_ (X.err_nonneg (hcc.le.trans hct) i)
    (X.hU c' hs0c' (hcc.trans_le hct) ga hga i) (by norm_num) (by norm_num) le_rfl)
  exact near_doubling_exp hu1.le (by linarith) hu.2.le X.hη0.le hd (by linarith [X.hη3]) (by linarith)

/-- **After a correction before `t`**: the errors are `≤ 1/4 + κ`. -/
lemma enter_le (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {c₀ : ℝ} (hc : M8.IsCorrectionTime ℓ ℓin c₀)
    (hs : M8.startTime ℓin ≤ c₀) (hct : c₀ < t) {g' : Λ → ℂ}
    (hg' : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt c₀) (walkMatrix c Λ) c₀ (M8.param E ℓ j) g') (i : Fin 3) :
    dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPath ℓ ℓin Hh Yt c₀) c₀ j g' i ≤ 1 / 4 + κ := by
  obtain ⟨g, hg, hJ⟩ := X.hjump c₀ hc hs hct.le (X.ratio_le' hct.le)
  refine (hJ g' hg' i).trans ?_
  have hL : dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) c₀ j g i ≤ 1 / 4 := by
    rcases hs.lt_or_eq with hlt | heq
    · obtain ⟨c', hint, hd | hF⟩ := prev_correction X.hL hc hlt
      · exact (X.left_doubling hct.le hint hd hg i).trans (by norm_num)
      · exact absurd (hF ▸ hct) (not_lt.2 X.htF)
    · subst heq
      exact X.hinit g hg i
  linarith

/-- **The left value at `s_fin`**: the errors are `≤ 3/8` (the shortened last interval). -/
lemma left_fin (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {c₀ c' : ℝ} (hct : c₀ ≤ t)
    (hint : IsCorrectionInterval ℓ ℓin c' c₀) {g : Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) (walkMatrix c Λ) c₀ (M8.param E ℓ j) g) (i : Fin 3) :
    dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) c₀ j g i ≤ 3 / 8 := by
  have ht1 := X.t_lt_one
  have hs0c' : M8.startTime ℓin ≤ c' := QD.Lib.M8Path.startTime_le_of_isCorrectionTime X.hL X.hLℓ hint.1
  have hcc := hint.2.2.1
  refine disp_interval_left X.hM X.hc X.hdeg (X.hzim ▸ X.hη0) X.hL X.hHc X.hHh X.hY (by linarith [X.hs0])
    (by linarith) i ?_ hg
  filter_upwards [Ioo_mem_nhdsLT hcc] with u hu
  have hut : u < t := hu.2.trans_le hct
  obtain ⟨gu, hgu⟩ := X.hEx u (by linarith [hu.1]) hut
  obtain ⟨ga, hga⟩ := X.hEx c' hs0c' (hcc.trans_le hct)
  refine ⟨gu, hgu, ?_⟩
  have hdp := X.hdamp c' c₀ hint u hu.1.le hu.2 (X.hRR u (by linarith [hu.1]) hut.le) (X.ratio_le hut.le) i ga gu
    (1 / 2) hga hgu fun t' h1 h2 g' hg' i' => X.hU t' (by linarith) (by linarith) g' hg' i'
  have hb : 0 ≤ ∫ t' in c'..u, heightLength (1 - t') (M8.eta ℓ j) ^ 2 :=
    intervalIntegral.integral_nonneg hu.1.le fun _ _ => sq_nonneg _
  exact hdp.trans (damp_interval hb X.hκ0 (X.enter_le hint.1 hs0c' (hcc.trans_le hct) hga i) (by norm_num)
    (by linarith [X.hκ]))

/-- The left value at a correction time `c ≤ t` has errors `≤ 3/8`. -/
lemma left_le (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {c₀ : ℝ} (hc : M8.IsCorrectionTime ℓ ℓin c₀)
    (hs : M8.startTime ℓin ≤ c₀) (hct : c₀ ≤ t) {g : Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) (walkMatrix c Λ) c₀ (M8.param E ℓ j) g) (i : Fin 3) :
    dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPathLeft ℓ ℓin Hh Yt c₀) c₀ j g i ≤ 3 / 8 := by
  rcases hs.lt_or_eq with hlt | heq
  · obtain ⟨c', hint, hd | -⟩ := prev_correction X.hL hc hlt
    · exact (X.left_doubling hct hint hd hg i).trans (by norm_num)
    · exact X.left_fin hct hint hg i
  · subst heq
    exact (X.hinit g hg i).trans (by norm_num)

/-- **The displacement errors at `t⁺` are `< 1/2`.** -/
theorem disp_lt (X : DispCtx c E ℓ ℓin κ Hh Yt RR j t) {g' : Λ → ℂ}
    (hg' : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g') (i : Fin 3) :
    dispErr (walkMatrix c Λ) E ℓ (M8.comparisonPath ℓ ℓin Hh Yt t) t j g' i < 1 / 2 := by
  by_cases htc : M8.IsCorrectionTime ℓ ℓin t
  · obtain ⟨g, hg, hJ⟩ := X.hjump t htc X.ht0 le_rfl (X.ratio_le' le_rfl)
    have h1 := hJ g' hg' i
    have h2 := X.left_le htc X.ht0 le_rfl hg i
    linarith [X.hκ]
  · obtain ⟨n, cs, hn1, -, -, hcs, -, -, hnext⟩ := exists_corrEnum X.hL X.hLℓ X.ht0
    obtain ⟨hcn, hcnt⟩ := hcs (n - 1) (by omega)
    have hlt : cs (n - 1) < t := lt_of_le_of_ne hcnt fun h => htc (h ▸ hcn)
    have hs0 : M8.startTime ℓin ≤ cs (n - 1) := QD.Lib.M8Path.startTime_le_of_isCorrectionTime X.hL X.hLℓ hcn
    obtain ⟨c'', hint⟩ := exists_next_correction X.hL hcn (hlt.trans_le X.htF)
    have htc'' : t < c'' := hnext c'' hint.2.1 hint.2.2.1
    obtain ⟨ga, hga⟩ := X.hEx _ hs0 hlt
    have hdp := X.hdamp _ c'' hint t hcnt htc'' (X.hRR t X.ht0 le_rfl) (X.ratio_le le_rfl) i ga g' (1 / 2) hga hg'
      fun t' h1 h2 g'' hg'' i' => by
        rcases h2.lt_or_eq with h | h
        · exact X.hU t' (hs0.trans h1) h g'' hg'' i'
        · subst h
          exact X.hUt htc g'' hg'' i'
    have hb : 0 ≤ ∫ t' in cs (n - 1)..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2 :=
      intervalIntegral.integral_nonneg hcnt fun _ _ => sq_nonneg _
    have h3 := damp_interval hb X.hκ0 (X.enter_le hcn hs0 hlt hga i) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by linarith [X.hκ] : κ + 1 / 100 ≤ 1 / 8)
    linarith

end DispCtx

end QD.M8Distances
