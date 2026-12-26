module

public import QD.Proofs.PResponse.PairData
public import QD.Proofs.PResponse.Triples
public import QD.Lib.LengthLarge
public import QD.Defs.M6.Initial

/-!
# Proposition 17.1, Step 1: the data of the net triples

"For each such pair … consider the datum `(Λ, E, 𝒢, {E₁+iη, E₂+iη})` … The bounds needed in Definition 10.2 follow from
`J^{800} ≤ n ≤ J^{800B}+1 ≤ J^{B³}`, `n^{-2} ≤ η ≤ J^{-10}`, `|Δ| ≤ (3/2)J^{2ν}η ≤ J^{0.005}η`."

* `datum_pair`: a triple `t` in the range gives the datum `(Λ, E, 𝒢, [E₁+iη, E₂+iη])` at level `j`.
* `datum_nil`: the datum `(Λ, E, 𝒢, [])` of Lemma 16.5.
* `initialParams_pair`: the upper parameters `[E₁+iη, E₂+iη]` pass the separation test of `M6.IsInitialParams`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The side bounds and the grid make a datum, once the parameters have a common admissible height. -/
lemma datum_of_height {lo hi B Cbulk E : ℝ} {M j n : ℕ} {𝒢 : Finpartition Λ} {Z : List ℂ} (hlo : -2 < lo)
    (hhi : hi < 2) (hCb : 0 ≤ Cbulk) (hE : E ∈ Set.Icc lo hi) (hΛ : IsCubeOfSide Λ n)
    (h90 : lengthJ M B j ^ (90 : ℝ) ≤ n) (hB3 : (n : ℝ) ≤ lengthJ M B j ^ (B ^ 3))
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) Λ 𝒢) (hZ : Z.length ≤ 2) {η : ℝ} (hη1 : (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (hη2 : η ≤ lengthJ M B j ^ (-10 : ℝ))
    (hZη : ∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ lengthJ M B j ^ (-10 : ℝ)) :
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 Z := by
  have e90 : Numbers.minSideExp = 90 := rfl
  have e10 : Numbers.paramExp = 10 := rfl
  refine ⟨hΛ, by rw [e90]; exact h90, hB3, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc hlo hhi hCb M j hE, h𝒢, hZ, η,
    hη1, by rw [e10]; exact hη2, ?_⟩
  rw [e10]
  exact hZη

/-- **The datum of a triple in the range** (proof of Proposition 17.1). -/
lemma datum_pair {lo hi B Cbulk E r ν : ℝ} {M j : ℕ} {𝒢 : Finpartition Λ} {t : ℝ × ℝ × ℝ} (hlo : -2 < lo)
    (hhi : hi < 2) (hCb : 0 ≤ Cbulk) (hE : E ∈ Set.Icc lo hi) (hΛ : IsCubeOfSide Λ ⌈r ^ 4⌉₊)
    (hJ : 1 ≤ lengthJ M B j) (hr : lengthJ M B j ^ (200 : ℝ) ≤ r) (hν : ν ≤ 1)
    (hsep : 3 / 2 * lengthJ M B j ^ (2 * ν) ≤ lengthJ M B j ^ (0.005 : ℝ))
    (h90 : lengthJ M B j ^ (90 : ℝ) ≤ (⌈r ^ 4⌉₊ : ℕ)) (hB3 : ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ≤ lengthJ M B j ^ (B ^ 3))
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) Λ 𝒢)
    (ht : IsM12Pair (lengthJ M B j) r ν E (up₁ t) (conj (up₂ t))) :
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ ⌈r ^ 4⌉₊ E 𝒢 [up₁ t, up₂ t] := by
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := pair_data hJ hr hν hsep ht
  rw [Complex.conj_conj] at d3 d5
  refine datum_of_height hlo hhi hCb hE hΛ h90 hB3 h𝒢 (by simp) d1 d2 fun z hz => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨rfl, d4⟩
  · exact ⟨d3, d5⟩

/-- **The datum `[]` of Lemma 16.5.** -/
lemma datum_nil {lo hi B Cbulk E : ℝ} {M j n : ℕ} {𝒢 : Finpartition Λ} (hlo : -2 < lo) (hhi : hi < 2)
    (hCb : 0 ≤ Cbulk) (hE : E ∈ Set.Icc lo hi) (hΛ : IsCubeOfSide Λ n) (hJ : 1 ≤ lengthJ M B j)
    (h90 : lengthJ M B j ^ (90 : ℝ) ≤ n) (hB3 : (n : ℝ) ≤ lengthJ M B j ^ (B ^ 3))
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) Λ 𝒢) :
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [] := by
  have hJ0 : 0 < lengthJ M B j := one_pos.trans_le hJ
  have h5 : lengthJ M B j ^ (5 : ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)).trans h90
  have hn0 : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hJ0 _).trans_le h5
  have hη : (n : ℝ) ^ (-2 : ℝ) ≤ lengthJ M B j ^ (-10 : ℝ) := by
    have e : lengthJ M B j ^ (-10 : ℝ) = (lengthJ M B j ^ (5 : ℝ)) ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hJ0.le]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h5 (by norm_num)
  exact datum_of_height hlo hhi hCb hE hΛ h90 hB3 h𝒢 (by simp) hη le_rfl (fun z hz => by simp at hz)

/-- The gap of two parameters is symmetric. -/
lemma norm_gap_comm (z w : ℂ) : ‖(w - conj z) / (2 * Complex.I)‖ = ‖(z - conj w) / (2 * Complex.I)‖ := by
  have e : w - conj z = -conj (z - conj w) := by
    rw [map_sub, Complex.conj_conj]
    ring
  rw [e, norm_div, norm_div, norm_neg, Complex.norm_conj]

/-- The gap of a parameter with itself is its height. -/
lemma norm_gap_self (z : ℂ) : ‖(z - conj z) / (2 * Complex.I)‖ = |z.im| := by
  have e : (z - conj z) / (2 * Complex.I) = (z.im : ℂ) := by
    rw [Complex.sub_conj]
    field_simp
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- **The separation test of Definition 10.2** for the parameters of a triple in the range (proof of
Proposition 17.1). -/
lemma initialParams_pair {J r ν E : ℝ} {t : ℝ × ℝ × ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν : ν ≤ 1)
    (hsep : 3 / 2 * J ^ (2 * ν) ≤ J ^ (0.005 : ℝ)) (ht : IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) :
    M6.IsInitialParams J ⌈r ^ 4⌉₊ [up₁ t, up₂ t] := by
  obtain ⟨d1, d2, -, -, -, d6⟩ := pair_data hJ hr hν hsep ht
  have hn : (0 : ℝ) < ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ J ^ (200 : ℝ) := Real.one_le_rpow hJ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((⌈r ^ 4⌉₊ : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (h1.trans hr)
      exact this.trans (Nat.le_ceil _)
    exact Real.rpow_pos_of_pos (one_pos.trans_le h2) _
  have hη : 0 < t.2.2 := by
    have := hn.trans_le d1
    simpa using this
  have hJ5 : t.2.2 ≤ J ^ (0.005 : ℝ) * t.2.2 :=
    le_mul_of_one_le_left hη.le (Real.one_le_rpow hJ (by norm_num))
  have h12 : ‖(up₁ t - conj (up₂ t)) / (2 * Complex.I)‖ ≤ J ^ (0.005 : ℝ) * t.2.2 := by
    simpa using d6
  refine ⟨Or.inr (by simp), t.2.2, by simpa using d1, by simpa using d2, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp
  · intro z hz z' hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    · exact ⟨rfl, by rw [norm_gap_self, up₁_im, abs_of_pos hη]; exact hJ5⟩
    · exact ⟨by simp, by rw [up₁_im]; exact h12⟩
    · exact ⟨by simp, by rw [norm_gap_comm, up₂_im]; exact h12⟩
    · exact ⟨rfl, by rw [norm_gap_self, up₂_im, abs_of_pos hη]; exact hJ5⟩

end QD.PResponse
