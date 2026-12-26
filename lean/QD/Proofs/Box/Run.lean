module

public import QD.Proofs.Box.Clip
public import QD.Statements.M1.Stability
public import QD.Defs.M8.Stopping
public import QD.Lib.M8Path
public import QD.Lib.MatrixRank
public import QD.Lib.ProfileBounds
public import QD.Lib.PersistShared
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.M8Stretch.StopPath

/-!
# Proposition 13.2: one sample on which nothing fails

On a sample with successful initialization, no stopping before `s_fin`, small rank of the corrections and `b` not too large, the
matrix of (13.3) exists for `s_fin^{-1/2} H_{s_fin}`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The last reached time-side -/

/-- The last reached time-side not after `(s, true)`: the data used to apply Lemma 13.10. -/
lemma exists_lastReached {a s : ℝ} (has : a ≤ s) (RL UL : ℝ → Prop) (h0 : RL a)
    (hclosed : ∀ T, (∀ u, a ≤ u → u < T → ∃ t, u < t ∧ RL t) → RL T) :
    ∃ p : ℝ × Bool, (p.1 < s ∨ (p.1 = s ∧ (p.2 = true → true = true))) ∧ a ≤ p.1 ∧
      (if p.2 = true then RL p.1 ∧ UL p.1 else RL p.1) ∧
      (∀ q : ℝ × Bool, (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)) →
        (q.1 < s ∨ (q.1 = s ∧ (q.2 = true → true = true))) →
          ¬ (if q.2 = true then RL q.1 ∧ UL q.1 else RL q.1)) ∧
      p.1 ≤ s ∧ (RL s → UL s → p = (s, true)) := by
  classical
  set A : Set ℝ := {t | a ≤ t ∧ t ≤ s ∧ RL t} with hA
  have hne : A.Nonempty := ⟨a, le_rfl, has, h0⟩
  have hbdd : BddAbove A := ⟨s, fun t ht => ht.2.1⟩
  set T := sSup A with hT
  have haT : a ≤ T := le_csSup hbdd ⟨le_rfl, has, h0⟩
  have hTs : T ≤ s := csSup_le hne fun t ht => ht.2.1
  have hRLT : RL T := by
    refine hclosed T fun u _ hu => ?_
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup hne hu
    exact ⟨t, hut, ht.2.2⟩
  have hmax : ∀ t, a ≤ t → t ≤ s → RL t → t ≤ T := fun t h1 h2 h3 => le_csSup hbdd ⟨h1, h2, h3⟩
  have hle : ∀ x : ℝ, x ≤ s → ∀ b : Bool, x < s ∨ (x = s ∧ (b = true → true = true)) := fun x hx _ =>
    hx.lt_or_eq.imp id fun h => ⟨h, fun _ => rfl⟩
  have hle' : ∀ x : ℝ, ∀ b : Bool, (x < s ∨ (x = s ∧ (b = true → true = true))) → x ≤ s := fun x _ h =>
    h.elim le_of_lt fun h => h.1.le
  refine ⟨(T, decide (UL T)), hle T hTs _, haT, ?_, fun q hpq hqs hR => ?_, hTs, fun h1 h2 => ?_⟩
  · by_cases h : UL T
    · simp [h, hRLT]
    · simp [h, hRLT]
  · have hqs' : q.1 ≤ s := hle' _ _ hqs
    have hRLq : RL q.1 := by
      split_ifs at hR
      exacts [hR.1, hR]
    rcases hpq with h | ⟨h1, h2, h3⟩
    · exact absurd (hmax q.1 (haT.trans h.le) hqs' hRLq) (not_le.2 h)
    · rw [ite_eq_left h3, ← h1] at hR
      exact (of_decide_eq_false h2) hR.2
  · have e : T = s := le_antisymm hTs (hmax s has le_rfl h1)
    rw [e, decide_eq_true h2]

/-! ### The corrections add up to the drift -/

/-- The drift integrals between consecutive times of a finite set add up. -/
lemma sum_driftIncrement (Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {sF : ℝ} (hsF : 0 ≤ sF)
    (hint : ∀ p q, IntervalIntegrable (fun u => Hdot u p q) volume 0 sF) (C : Finset ℝ)
    (hC : ∀ x ∈ C, 0 < x ∧ x ≤ sF) :
    ∑ x ∈ C, M8.driftIncrement Hdot (sSup ({0} ∪ {y | y ∈ C ∧ y < x})) x =
      M8.driftIncrement Hdot 0 (sSup ({0} ∪ (C : Set ℝ))) := by
  classical
  induction C using Finset.induction_on_max with
  | empty =>
    rw [Finset.sum_empty, Finset.coe_empty, union_empty, csSup_singleton]
    ext p q
    change (0 : ℂ) = ∫ u in (0 : ℝ)..0, Hdot u p q
    rw [intervalIntegral.integral_same]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have haC := hC a (Finset.mem_insert_self _ _)
    have h1 : ∀ x ∈ s, {y | y ∈ insert a s ∧ y < x} = {y | y ∈ s ∧ y < x} := by
      intro x hx
      ext y
      simp only [mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hy⟩
        · exact absurd hy (not_lt.2 (ha x hx).le)
        · exact ⟨h, hy⟩
      · exact fun h => ⟨Or.inr h.1, h.2⟩
    have h2 : {y | y ∈ insert a s ∧ y < a} = (s : Set ℝ) := by
      ext y
      simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_coe]
      constructor
      · rintro ⟨rfl | h, hy⟩
        · exact absurd hy (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, ha y h⟩
    have h3 : sSup ({0} ∪ ((insert a s : Finset ℝ) : Set ℝ)) = a := by
      refine IsGreatest.csSup_eq ⟨Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self _ _)), ?_⟩
      rintro y (hy | hy)
      · rw [mem_singleton_iff.1 hy]
        exact haC.1.le
      · rcases Finset.mem_insert.1 hy with h | h
        exacts [h.le, (ha y h).le]
    set m := sSup ({0} ∪ (s : Set ℝ)) with hm
    have hmm : m ∈ ({0} ∪ (s : Set ℝ)) :=
      Set.Nonempty.csSup_mem ⟨0, Or.inl rfl⟩ ((finite_singleton _).union s.finite_toSet)
    have hm0 : 0 ≤ m ∧ m ≤ a := by
      rcases hmm with h | h
      · rw [mem_singleton_iff.1 h]
        exact ⟨le_rfl, haC.1.le⟩
      · exact ⟨(hC m (Finset.mem_insert_of_mem h)).1.le, (ha m h).le⟩
    rw [Finset.sum_insert has, h2, h3, ← hm,
      Finset.sum_congr rfl fun x hx => by rw [h1 x hx],
      ih fun x hx => hC x (Finset.mem_insert_of_mem hx), add_comm]
    ext p q
    have hsub : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ sF → IntervalIntegrable (fun u => Hdot u p q) volume c d := by
      intro c d hc hcd hd
      refine (hint p q).mono_set ?_
      rw [uIcc_of_le hcd, uIcc_of_le hsF]
      exact Icc_subset_Icc hc hd
    exact intervalIntegral.integral_add_adjacent_intervals (hsub 0 m le_rfl hm0.1 (hm0.2.trans haC.2))
      (hsub m a hm0.1 hm0.2 haC.2)

lemma rank_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (QD.Lib.MatrixRank.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### One sample -/

/-- The inserted corrections are Hermitian. -/
lemma isHermitian_of_rule {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁' : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ} {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ}
    (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁' Hhat Hdot Ytilde g₀) (s : ℝ)
    (hs : M8.IsCorrectionTime ℓ ℓin s) : (Ytilde s).IsHermitian := by
  have h := hrule s hs
  by_cases hr : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s
  · obtain ⟨G, N, B, assign, xQ, -, -, he⟩ := h.1 hr
    rw [he]
    exact QD.Lib.M8Path.isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
  · rw [h.2 hr]
    exact Matrix.isHermitian_zero

lemma isHermitian_comparisonPath {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin)
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) (t : ℝ) :
    (M8.comparisonPath ℓ ℓin Hhat Ytilde t).IsHermitian := by
  rw [QD.Lib.M8Path.comparisonPath_eq hL]
  exact (hH t).add (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add)
    Matrix.isHermitian_zero fun x hx =>
      hY x ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.1 (Finset.mem_filter.1 hx).1))

/-- **The matrix of (13.3) on a sample on which nothing fails.** -/
lemma deterministic_at (hstab : QD.Stability.Stmt) (hclip : QD.M5Clipping.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin κ C₁ r c₁ C₁' : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {n qpol qStar : ℕ} {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hCpr : 0 ≤ Cpr) (hqin : 0 ≤ qin) (hℓin : 2 ≤ ℓin)
    (hℓinℓ : ℓin ≤ ℓ) (hKℓ : 2 * (M8.radius ℓin + 1 + 3) ^ 3 ≤ ℓin) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hm : ‖scStieltjes (M8.param E ℓ 0)‖ ≤ 1) (hmκ : κ ≤ (scStieltjes (M8.param E ℓ 0)).im) (hμ₀ : μ₀ ≤ κ / 4)
    (hd : ℓin ^ (-0.01 : ℝ) ≤ κ / 4) (hd1 : ℓin ^ (-0.01 : ℝ) ≤ 1) (hn : 0 < n) (hΛobs : IsCubeOfSide Λobs n)
    (hsub : Λobs ⊆ Λ) (hH : H.IsHermitian) (hHhat : ∀ s, (Hhat s).IsHermitian)
    (hint : ∀ p q, IntervalIntegrable (fun u => Hdot u p q) volume 0 (M8.finTime ℓ))
    (hid : H = Hhat (M8.finTime ℓ) + M8.driftIncrement Hdot 0 (M8.finTime ℓ))
    (hrule : M8.IsCorrectionRule (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁' Hhat Hdot Ytilde g₀)
    (hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ (M8.finTime ℓ))
    (hUR : M8.UnstoppedRight (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qStar Hhat Ytilde g₀ (M8.finTime ℓ))
    (hrank : (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧
        M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s'),
      ((M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ ℓin s') s' - Ytilde s').rank : ℝ)) ≤ r)
    (hsmall : 2 * r * ℓin ^ (10 : ℕ) ≤ (κ / 4) ^ 2 * M * n)
    (hsq : ∀ g : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.finTime ℓ)) (walkMatrix c Λ)
        (M8.finTime ℓ) (M8.param E ℓ 0) g →
      M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.finTime ℓ)) (walkMatrix c Λ)
        (M8.finTime ℓ) (M8.param E ℓ 0) g) ≤ ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5) :
    ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      M8.BoxBounds (κ / 4) 10 E ℓ ℓin n Λobs (((√(M8.finTime ℓ))⁻¹ : ℝ) • H) Y ∧
      ((∀ g' : Λ → ℂ, IsUpperSolution (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ 0) g' →
          ∀ x : Λ, ‖block (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
            (M8.param E ℓ 0) g') x x‖ ≤ C₁) → M8.BoxDiagBound (C₁ + 1) Λobs Y) := by
  classical
  set S := walkMatrix c Λ with hS
  set sF := M8.finTime ℓ with hsF
  set s₀ := M8.startTime ℓin with hs₀
  set z := M8.param E ℓ 0 with hz
  have hℓ2 : 2 ≤ ℓ := hℓin.trans hℓinℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓin1 : 1 ≤ ℓin := by linarith
  have hsq4 : ∀ x : ℝ, 2 ≤ x → 0 < x ^ (-2 : ℝ) ∧ x ^ (-2 : ℝ) ≤ 1 / 4 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    refine ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩
    rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith only [hx])
  have hsF1 : 1 / 2 ≤ sF ∧ sF < 1 := by
    have h := hsq4 ℓ hℓ2
    rw [hsF, M8.finTime]
    constructor <;> linarith
  have hsF0 : 0 ≤ sF := by linarith
  have hs₀1 : 3 / 4 ≤ s₀ ∧ s₀ ≤ 1 := by
    have h := hsq4 ℓin hℓin
    rw [hs₀, M8.startTime]
    constructor <;> linarith
  have hη : M8.eta ℓ 0 = 1 - sF := by
    rw [hsF, M8.finTime, M8.eta, pow_zero, one_mul]
    ring
  have hzim : z.im = 1 - sF := by
    rw [← hη, hz]
    simp [M8.param]
  have hz0 : 0 < z.im := by
    rw [hzim]
    linarith
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg
  have hrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have huniq : ∀ (K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), K.IsHermitian → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ g g' : Λ → ℂ,
      IsUpperSolution K S s z g → IsUpperSolution K S s z g' → g = g' := fun K hK s h0 h1 g g' hg hg' =>
    ((hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM K hK s h0 h1).1 z hz0).unique hg hg'
  -- the corrections are Hermitian
  have hY := isHermitian_of_rule hrule
  set H' := M8.comparisonPath ℓ ℓin Hhat Ytilde sF with hH'
  set C := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hℓin1).toFinset with hCd
  have hCm : ∀ x, x ∈ C ↔ M8.IsCorrectionTime ℓ ℓin x := fun x => Set.Finite.mem_toFinset _
  set C' := C.filter (· ≤ sF) with hC'
  have hH'e : H' = Hhat sF + ∑ x ∈ C', Ytilde x := QD.Lib.M8Path.comparisonPath_eq hℓin1 sF
  have hH'H : H'.IsHermitian := isHermitian_comparisonPath hℓin1 hHhat hY sF
  -- initialization
  obtain ⟨hRL, hULF⟩ := hRR
  obtain ⟨hinit, hg₀, hbefore⟩ := hRL
  have hg₀0 := hg₀ 0 (Nat.zero_le _)
  rw [← hz, ← hs₀] at hg₀0
  set G₀ := shiftedResolvent (Hhat s₀) S s₀ z (g₀ 0) with hG₀
  have hcl : M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z (Hhat s₀) (g₀ 0) := by
    obtain ⟨g, hg, hcl⟩ := hinit.2 0 (Nat.zero_le _)
    rw [← hz, ← hs₀] at hg
    rw [← hz, ← hs₀] at hcl
    rwa [huniq _ (hHhat _) s₀ (by linarith) hs₀1.2 g (g₀ 0) hg hg₀0] at hcl
  have hR0 : 0 ≤ M8.radius ℓin := Real.rpow_nonneg (by linarith) _
  have hG₀xx : ∀ x, ‖block G₀ x x‖ ≤ M8.radius ℓin := by
    intro x
    have h := hcl.1.2.2 x x
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
    refine h.trans (mul_le_of_le_one_right hR0 ?_)
    exact QD.Lib.ProfileBounds.profile_le_one hCpr hqin (by linarith) _ _
  -- the branch at `s_fin`
  obtain ⟨g, hg, -, -, hoff, -⟩ := hUR 0 (Nat.zero_le _)
  rw [← hz, ← hH'] at hg
  rw [← hz, ← hH', ← hs₀] at hoff
  set G := shiftedResolvent H' S sF z g with hG
  set d := ℓin ^ (-0.01 : ℝ) with hdd
  have hoffx : ∀ x, ‖block (G - G₀) x x‖ ≤ d := by
    intro x
    have h := hoff x x
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
    exact h.le
  have hgd : ∀ x, ‖g x - g₀ 0 x‖ ≤ d := by
    intro x
    have e : g x - g₀ 0 x = siteTrace (G - G₀) x := by
      rw [hg.2.1.2 x, hg₀0.2.1.2 x, ← hG, ← hG₀]
      unfold siteTrace
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [e]
    refine (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans ?_
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact hoffx x
  have hg₀R : ∀ x, ‖g₀ 0 x‖ ≤ M8.radius ℓin := by
    intro x
    rw [hg₀0.2.1.2 x, ← hG₀]
    refine (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans ?_
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact hG₀xx x
  have hgK : ∀ x, ‖g x‖ ≤ M8.radius ℓin + 1 := by
    intro x
    have h1 := norm_add_le (g₀ 0 x) (g x - g₀ 0 x)
    rw [add_sub_cancel] at h1
    exact h1.trans (add_le_add (hg₀R x) ((hgd x).trans hd1))
  have hcard : (Finset.univ.filter fun x : Λ => x.1 ∈ Λobs).card = n ^ 3 := by
    rw [← QD.Lib.PersistShared.card_cube hΛobs]
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun a _ b _ h => Subtype.ext h) fun y hy => ?_
    exact ⟨⟨y, hsub hy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hrms : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Λobs), ‖g₀ 0 x - scStieltjes z‖ ^ 2 ≤
      (κ / 4) ^ 2 * (n : ℝ) ^ 3 := by
    have h := hcl.2.2.2.1
    have h' := h.trans hμ₀
    unfold rmsDeviation boxMean at h'
    rw [Real.sqrt_le_left (by positivity), QD.Lib.PersistShared.card_cube hΛobs] at h'
    have hn3 : (0 : ℝ) < ((n ^ 3 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hn3] at h'
    refine h'.trans_eq ?_
    push_cast
    ring
  -- the rank
  have hC'pos : ∀ x ∈ C', 0 < x ∧ x ≤ sF := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have h3 := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hℓin1 hℓinℓ ((hCm x).1 h1)
    rw [← hs₀] at h3
    exact ⟨by linarith [hs₀1.1], h2⟩
  have hsFC : sF ∈ C' := Finset.mem_filter.2 ⟨(hCm _).2 (Or.inr (Or.inr hsF)), le_rfl⟩
  have hsup : sSup ({0} ∪ (C' : Set ℝ)) = sF := by
    refine IsGreatest.csSup_eq ⟨Or.inr hsFC, ?_⟩
    rintro y (hy | hy)
    · rw [mem_singleton_iff.1 hy]
      exact hsF0
    · exact (hC'pos y hy).2
  have hprev : ∀ x ∈ C', M8.prevCorrectionTime ℓ ℓin x = sSup ({0} ∪ {y | y ∈ C' ∧ y < x}) := by
    intro x hx
    unfold M8.prevCorrectionTime
    congr 2
    ext y
    simp only [mem_ofPred_eq, hC', Finset.mem_filter, hCm]
    exact ⟨fun h => ⟨⟨h.1, h.2.le.trans (hC'pos x hx).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hdiff : H - H' = ∑ x ∈ C', (M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ ℓin x) x - Ytilde x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun x hx => by rw [hprev x hx],
      sum_driftIncrement Hdot hsF0 hint C' hC'pos, hsup, hid, hH'e]
    abel
  set RR : ℝ → Prop := fun s' =>
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s' with hRRd
  have hRRC : ∀ x ∈ C', RR x := by
    intro x hx
    have hxF := (hC'pos x hx).2
    have hx0 := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hℓin1 hℓinℓ ((hCm x).1 (Finset.mem_filter.1 hx).1)
    refine ⟨⟨hinit, hg₀, fun u h1 h2 => hbefore u h1 (h2.trans_le hxF)⟩, ?_⟩
    rcases hxF.lt_or_eq with h | h
    · exact (hbefore x hx0 h).1
    · rw [h]
      exact hULF
  have hrk : ((H - H').rank : ℝ) ≤ r := by
    have hfin : {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ RR s'}.Finite :=
      (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hℓin1).subset fun s h => h.1
    set f : ℝ → ℝ := fun s' =>
      ((M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ ℓin s') s' - Ytilde s').rank : ℝ) with hf
    have e : (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ RR s'), f s') = ∑ s' ∈ hfin.toFinset, f s' :=
      finsum_mem_eq_finite_toFinset_sum f hfin
    have h1 : C' ⊆ hfin.toFinset := fun x hx =>
      hfin.mem_toFinset.2 ⟨(hCm x).1 (Finset.mem_filter.1 hx).1, hRRC x hx⟩
    have h2 : ((H - H').rank : ℝ) ≤ ∑ x ∈ C', f x := by
      rw [hdiff]
      simp only [hf]
      exact_mod_cast rank_sum_le C' _
    refine h2.trans ((Finset.sum_le_sum_of_subset_of_nonneg h1 fun x _ _ => Nat.cast_nonneg _).trans ?_)
    rw [← e]
    exact hrank
  obtain ⟨Y, hbb, hdiag⟩ := box_final hclip hM hS0 hrow hH hH'H (s := sF) (E := E) (K := M8.radius ℓin + 1) (ℓ := ℓ)
    (ℓin := ℓin) hsF1.1 hsF1.2 (by rw [hsF, M8.finTime]; ring) (z := z)
    (by rw [← hη, hz, hsF]; rfl) hg (by linarith) hgK hℓin1 hKℓ hcard hκ hκ1 hm hmκ
    hrms hgd hd (hsq g hg) hrk hsmall
  refine ⟨Y, hbb, fun hD => hdiag _ fun x _ => ?_⟩
  have h1 := hD (g₀ 0) hg₀0 x
  rw [← hG₀] at h1
  have e : block G x x = block G₀ x x + block (G - G₀) x x := by
    ext a b
    change G (x, a) (x, b) = G₀ (x, a) (x, b) + (G (x, a) (x, b) - G₀ (x, a) (x, b))
    ring
  rw [← hG, e]
  exact (norm_add_le _ _).trans (add_le_add h1 ((hoffx x).trans hd1))

end QD.Box
