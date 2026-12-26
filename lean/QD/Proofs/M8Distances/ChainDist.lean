module

public import QD.Proofs.M8Distances.ChainNear
public import QD.Proofs.M8Distances.ChainPts
public import QD.Proofs.M8Distances.MeshCont

/-!
# Lemma 13.8, the strict-bounds step: the distances along the interleaved chain of a reached time (proof of Lemma 13.8)

The chain `c₀⁻, c₀⁺, …, c_{n-1}⁻, c_{n-1}⁺, t` of `chainPt` carries the times, trace data and two-resolvent data
(`chainPt n (cs, vm, Xm) (cs, vp, Xp) (t, vt, Xt)`). Its links are the jumps at the correction times (no time passes,
`cont_0 = id`) and the intervals `[c_i, c_{i+1})` (and the last one `[c_{n-1}, t]`). `distOpp_interleave_le`,
`distSame_interleave_le`: with every datum within `ρ` of its reference (`ρ ≤ R₀`, `Cρ ≤ R₀`), the start within `μ ≤ R₀`, jumps
`≤ ε_J` and intervals `≤ ε_I`, the distance at `t` is `≤ Cμ + C n(ε_J + ε_I)` (`distOpp_chain_near`, `distSame_chain_near`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M8Distances

section Pts

variable {α : Type*} {n : ℕ} {Am Ap : ℕ → α} {At : α}

/-- A property of every point of the interleaved chain. -/
lemma forall_chainPt {P : α → Prop} (hm : ∀ i < n, P (Am i)) (hp : ∀ i < n, P (Ap i)) (ht : P At) :
    ∀ j ≤ 2 * n, P (chainPt n Am Ap At j) := by
  intro j hj
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · by_cases hi : i < n
    · rw [chainPt_even hi]
      exact hm i hi
    · obtain rfl : i = n := by omega
      rw [chainPt_last]
      exact ht
  · rw [chainPt_odd]
    exact hp i (by omega)

end Pts

/-- A sum over `range (2n)` in pairs, in any commutative monoid. -/
lemma sum_range_two_mul_pairs {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- The sum over the links `1, …, 2n` of the chain, in pairs (jump, interval). -/
lemma sum_Icc_two_mul_pairs {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * n), f j = ∑ i ∈ Finset.range n, (f (2 * i + 1) + f (2 * i + 1 + 1)) := by
  have e : Finset.Icc 1 (2 * n) = Finset.Ico 1 (2 * n + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range, show 2 * n + 1 - 1 = 2 * n by omega, sum_range_two_mul_pairs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm 1 (2 * i), add_comm 1 (2 * i + 1)]

/-- The times of the interleaved chain are monotone. -/
lemma chainPt_time_mono {n : ℕ} {cs : ℕ → ℝ} {t : ℝ} {β : Type*} {bm bp : ℕ → β} {bt : β}
    (hmono : ∀ i, i + 1 < n → cs i ≤ cs (i + 1)) (hlast : cs (n - 1) ≤ t) :
    ∀ j < 2 * n, (chainPt n (fun i => (cs i, bm i)) (fun i => (cs i, bp i)) (t, bt) j).1 ≤
      (chainPt n (fun i => (cs i, bm i)) (fun i => (cs i, bp i)) (t, bt) (j + 1)).1 := by
  intro j hj
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [chainPt_even (by omega), chainPt_odd]
  · have hi : i < n := by omega
    rw [chainPt_odd, chainPt_after hi]
    split_ifs with h
    · exact hmono i h
    · obtain rfl : i = n - 1 := by omega
      exact hlast

/-- **The opposite-sign distance along the interleaved chain.** -/
theorem distOpp_interleave_le (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    let S := walkMatrix c Λ
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let D : ℝ → (Λ → ℂ) → Matrix Λ Λ ℂ → ℝ≥0∞ := fun s v X =>
      distOpp S (cellAverage 𝒢) (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s (scStieltjes z) (scStieltjes (conj z)))
    ∀ (n : ℕ) (cs : ℕ → ℝ) (t : ℝ) (vm vp : ℕ → Λ → ℂ) (vt : Λ → ℂ) (Xm Xp : ℕ → Matrix Λ Λ ℂ)
      (Xt : Matrix Λ Λ ℂ) (μ ρ εJ εI : ℝ),
      1 ≤ n → 0 ≤ cs 0 → (∀ i, i + 1 < n → cs i ≤ cs (i + 1)) → cs (n - 1) ≤ t → t ≤ 1 →
      (∀ i < n, WardPair S (1 - cs i) Δ (vm i) (Xm i) ∧ WardPair S (1 - cs i) Δ (vp i) (Xp i)) →
      WardPair S (1 - t) Δ vt Xt →
      μ ≤ R₀ → 0 ≤ ρ → ρ ≤ R₀ → C * ρ ≤ R₀ → 0 ≤ εJ → 0 ≤ εI →
      D (cs 0) (vm 0) (Xm 0) ≤ ENNReal.ofReal μ →
      (∀ i < n, D (cs i) (vm i) (Xm i) ≤ ENNReal.ofReal ρ ∧ D (cs i) (vp i) (Xp i) ≤ ENNReal.ofReal ρ) →
      D t vt Xt ≤ ENNReal.ofReal ρ →
      (∀ i < n, distOpp S (cellAverage 𝒢) (1 - cs i) Δ vs (vm i) (Xm i) (vp i) (Xp i) ≤ ENNReal.ofReal εJ) →
      (∀ i, i + 1 < n → distOpp S (cellAverage 𝒢) (1 - cs (i + 1)) Δ vs (vp i)
        (continuation S (cs (i + 1) - cs i) (Xp i)) (vm (i + 1)) (Xm (i + 1)) ≤ ENNReal.ofReal εI) →
      distOpp S (cellAverage 𝒢) (1 - t) Δ vs (vp (n - 1)) (continuation S (t - cs (n - 1)) (Xp (n - 1))) vt Xt ≤
        ENNReal.ofReal εI →
      D t vt Xt ≤ ENNReal.ofReal C * ENNReal.ofReal μ + ENNReal.ofReal C * ENNReal.ofReal (n * (εJ + εI)) := by
  obtain ⟨R₀, C, hR₀, hC0, hch⟩ := distOpp_chain_near hC hK hc0 hc1 ha hab hb
  refine ⟨R₀, C, hR₀, hC0, fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 => ?_⟩
  intro S Δ vs D n cs t vm vp vt Xm Xp Xt μ ρ εJ εI hn hcs0 hmono hlast ht1 hWi hWt hμ hρ0 hρ hCρ hεJ hεI hd0 hdi hdt
    hJ hI hT
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℝ × (Λ → ℂ) × Matrix Λ Λ ℂ,
      T = chainPt n (fun i => (cs i, vm i, Xm i)) (fun i => (cs i, vp i, Xp i)) (t, vt, Xt) := ⟨_, rfl⟩
  have hT0 : T 0 = (cs 0, vm 0, Xm 0) := by
    rw [hTdef]
    exact chainPt_even (n := n) (Am := fun i => (cs i, vm i, Xm i)) (Ap := fun i => (cs i, vp i, Xp i))
      (At := (t, vt, Xt)) (i := 0) (by omega)
  have hTk : T (2 * n) = (t, vt, Xt) := by
    rw [hTdef]
    exact chainPt_last
  have hmT : ∀ j < 2 * n, (T j).1 ≤ (T (j + 1)).1 := by
    rw [hTdef]
    exact chainPt_time_mono (bm := fun i => (vm i, Xm i)) (bp := fun i => (vp i, Xp i)) (bt := (vt, Xt)) hmono hlast
  have hWT : ∀ j ≤ 2 * n, WardPair S (1 - (T j).1) Δ (T j).2.1 (T j).2.2 := by
    rw [hTdef]
    exact forall_chainPt (Am := fun i => (cs i, vm i, Xm i)) (Ap := fun i => (cs i, vp i, Xp i)) (At := (t, vt, Xt))
      (P := fun p => WardPair S (1 - p.1) Δ p.2.1 p.2.2) (fun i hi => (hWi i hi).1)
      (fun i hi => (hWi i hi).2) hWt
  have hdT : ∀ j ≤ 2 * n, distOpp S (cellAverage 𝒢) (1 - (T j).1) Δ vs (T j).2.1 (T j).2.2 (fun _ => vs)
      (walkKernel S (T j).1 (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal ρ := by
    rw [hTdef]
    exact forall_chainPt (Am := fun i => (cs i, vm i, Xm i)) (Ap := fun i => (cs i, vp i, Xp i)) (At := (t, vt, Xt))
      (P := fun p => D p.1 p.2.1 p.2.2 ≤ ENNReal.ofReal ρ) (fun i hi => (hdi i hi).1)
      (fun i hi => (hdi i hi).2) hdt
  have hs0 : 0 ≤ (T 0).1 := by rw [hT0]; exact hcs0
  have hsk : (T (2 * n)).1 ≤ 1 := by rw [hTk]; exact ht1
  have hd0' : distOpp S (cellAverage 𝒢) (1 - (T 0).1) Δ vs (T 0).2.1 (T 0).2.2 (fun _ => vs)
      (walkKernel S (T 0).1 (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ := by
    rw [hT0]
    exact hd0
  have hmain := hch Λ hΛ c hc hdeg 𝒢 z hz hη hη1 (2 * n) (fun j => (T j).1) (fun j => (T j).2.1) (fun j => (T j).2.2)
    μ ρ hs0 hmT hsk hWT hμ hρ0 hρ hCρ hd0' hdT
  rw [hTk] at hmain
  refine hmain.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  rw [sum_Icc_two_mul_pairs]
  have hpair : ∀ i ∈ Finset.range n,
      distOpp S (cellAverage 𝒢) (1 - (T (2 * i + 1)).1) Δ vs (T (2 * i + 1 - 1)).2.1
          (continuation S ((T (2 * i + 1)).1 - (T (2 * i + 1 - 1)).1) (T (2 * i + 1 - 1)).2.2)
          (T (2 * i + 1)).2.1 (T (2 * i + 1)).2.2 +
        distOpp S (cellAverage 𝒢) (1 - (T (2 * i + 1 + 1)).1) Δ vs (T (2 * i + 1 + 1 - 1)).2.1
          (continuation S ((T (2 * i + 1 + 1)).1 - (T (2 * i + 1 + 1 - 1)).1) (T (2 * i + 1 + 1 - 1)).2.2)
          (T (2 * i + 1 + 1)).2.1 (T (2 * i + 1 + 1)).2.2 ≤ ENNReal.ofReal εJ + ENNReal.ofReal εI := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hTdef, chainPt_even hi', chainPt_odd, chainPt_after hi']
    refine add_le_add ?_ ?_
    · simp only [sub_self, continuation_zero]
      exact hJ i hi'
    · split_ifs with h
      · exact hI i h
      · obtain rfl : i = n - 1 := by omega
        exact hT
  refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_add hεJ hεI,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- **The equal-sign distance along the interleaved chain.** -/
theorem distSame_interleave_le (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    let S := walkMatrix c Λ
    let D : ℝ → Matrix Λ Λ ℂ → ℝ := fun s X => distSame (1 - s) z.im X (walkKernel S s (scStieltjes z) (scStieltjes z))
    ∀ (n : ℕ) (cs : ℕ → ℝ) (t : ℝ) (Xm Xp : ℕ → Matrix Λ Λ ℂ) (Xt : Matrix Λ Λ ℂ) (μ ρ εJ εI : ℝ),
      1 ≤ n → 0 ≤ cs 0 → (∀ i, i + 1 < n → cs i ≤ cs (i + 1)) → cs (n - 1) ≤ t → t ≤ 1 →
      μ ≤ R₀ → 0 ≤ ρ → ρ ≤ R₀ → C * ρ ≤ R₀ →
      D (cs 0) (Xm 0) ≤ μ → (∀ i < n, D (cs i) (Xm i) ≤ ρ ∧ D (cs i) (Xp i) ≤ ρ) → D t Xt ≤ ρ →
      (∀ i < n, distSame (1 - cs i) z.im (Xm i) (Xp i) ≤ εJ) →
      (∀ i, i + 1 < n → distSame (1 - cs (i + 1)) z.im (continuation S (cs (i + 1) - cs i) (Xp i)) (Xm (i + 1)) ≤ εI) →
      distSame (1 - t) z.im (continuation S (t - cs (n - 1)) (Xp (n - 1))) Xt ≤ εI →
      D t Xt ≤ C * μ + C * (n * (εJ + εI)) := by
  obtain ⟨R₀, C, hR₀, hC0, hch⟩ := distSame_chain_near hC hK hc0 hc1 ha hab hb
  refine ⟨R₀, C, hR₀, hC0, fun Λ hΛ c hc hdeg z hz hη hη1 => ?_⟩
  intro S D n cs t Xm Xp Xt μ ρ εJ εI hn hcs0 hmono hlast ht1 hμ hρ0 hρ hCρ hd0 hdi hdt hJ hI hT
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℝ × Matrix Λ Λ ℂ,
      T = chainPt n (fun i => (cs i, Xm i)) (fun i => (cs i, Xp i)) (t, Xt) := ⟨_, rfl⟩
  have hT0 : T 0 = (cs 0, Xm 0) := by
    rw [hTdef]
    exact chainPt_even (n := n) (Am := fun i => (cs i, Xm i)) (Ap := fun i => (cs i, Xp i)) (At := (t, Xt)) (i := 0)
      (by omega)
  have hTk : T (2 * n) = (t, Xt) := by
    rw [hTdef]
    exact chainPt_last
  have hmT : ∀ j < 2 * n, (T j).1 ≤ (T (j + 1)).1 := by
    rw [hTdef]
    exact chainPt_time_mono (bm := Xm) (bp := Xp) (bt := Xt) hmono hlast
  have hdT : ∀ j ≤ 2 * n, distSame (1 - (T j).1) z.im (T j).2 (walkKernel S (T j).1 (scStieltjes z) (scStieltjes z)) ≤
      ρ := by
    rw [hTdef]
    exact forall_chainPt (Am := fun i => (cs i, Xm i)) (Ap := fun i => (cs i, Xp i)) (At := (t, Xt))
      (P := fun p => D p.1 p.2 ≤ ρ) (fun i hi => (hdi i hi).1) (fun i hi => (hdi i hi).2) hdt
  have hs0 : 0 ≤ (T 0).1 := by rw [hT0]; exact hcs0
  have hsk : (T (2 * n)).1 ≤ 1 := by rw [hTk]; exact ht1
  have hd0' : distSame (1 - (T 0).1) z.im (T 0).2 (walkKernel S (T 0).1 (scStieltjes z) (scStieltjes z)) ≤ μ := by
    rw [hT0]
    exact hd0
  have hmain := hch Λ hΛ c hc hdeg z hz hη hη1 (2 * n) (fun j => (T j).1) (fun j => (T j).2) μ ρ hs0 hmT hsk hμ hρ0 hρ
    hCρ hd0' hdT
  rw [hTk] at hmain
  refine hmain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC0.le))
  rw [sum_Icc_two_mul_pairs]
  have hpair : ∀ i ∈ Finset.range n,
      distSame (1 - (T (2 * i + 1)).1) z.im
          (continuation S ((T (2 * i + 1)).1 - (T (2 * i + 1 - 1)).1) (T (2 * i + 1 - 1)).2) (T (2 * i + 1)).2 +
        distSame (1 - (T (2 * i + 1 + 1)).1) z.im
          (continuation S ((T (2 * i + 1 + 1)).1 - (T (2 * i + 1 + 1 - 1)).1) (T (2 * i + 1 + 1 - 1)).2)
          (T (2 * i + 1 + 1)).2 ≤ εJ + εI := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hTdef, chainPt_even hi', chainPt_odd, chainPt_after hi']
    refine add_le_add ?_ ?_
    · simp only [sub_self, continuation_zero]
      exact hJ i hi'
    · split_ifs with h
      · exact hI i h
      · obtain rfl : i = n - 1 := by omega
        exact hT
  refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end QD.M8Distances
