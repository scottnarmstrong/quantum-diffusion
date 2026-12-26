module

public import QD.Defs.M13.RowsEvent
public import QD.Lib.LengthLarge

/-!
# Proposition 18.2, piece (a): the entries of the prescribed lists

§18.1. The lists of Step 1 consist of the real reference `(E, 0, [E])`, upper parameters
and pairs of upper parameters at a common height `η`. An upper list is admissible for Definition 10.2 (`M6.IsInitialParams`)
when the
real parts differ by at most `A η` with `√(1 + A²/4) ≤ J^{0.005}` (`isAdmissibleSecondParam_of`, `isInitialParams_of`); for the
pairs of (18.1) with twice the real-part range, `A = 4 J^{2ν₁}`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.Rowslattice

/-- **Admissible second parameter**: equal heights `η > 0` and real parts within `A η`, `√(1 + A²/4) ≤ J^{0.005}`. -/
lemma isAdmissibleSecondParam_of {J A η : ℝ} {z z' : ℂ} (hz : z.im = η) (hz' : z'.im = η) (hη : 0 < η)
    (hre : |z.re - z'.re| ≤ A * η) (hA : √(1 + A ^ 2 / 4) ≤ J ^ (0.005 : ℝ)) : M6.IsAdmissibleSecondParam J z z' := by
  refine ⟨hz'.trans hz.symm, ?_⟩
  have hw : ‖(z - conj z') / (2 * Complex.I)‖ = ‖z - conj z'‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have hre' : (z - conj z').re = z.re - z'.re := by simp
  have him' : (z - conj z').im = 2 * η := by simp [hz, hz']; ring
  have hn : ‖z - conj z'‖ = √((z.re - z'.re) ^ 2 + (2 * η) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre', him']
  have hsq : (z.re - z'.re) ^ 2 ≤ (A * η) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hle : √((z.re - z'.re) ^ 2 + (2 * η) ^ 2) ≤ 2 * η * √(1 + A ^ 2 / 4) := by
    have e : (2 * η) ^ 2 * (1 + A ^ 2 / 4) = (A * η) ^ 2 + (2 * η) ^ 2 := by ring
    have k : √((z.re - z'.re) ^ 2 + (2 * η) ^ 2) ≤ √((2 * η) ^ 2 * (1 + A ^ 2 / 4)) :=
      Real.sqrt_le_sqrt (by rw [e]; linarith)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at k
  rw [hw, hn, hz]
  have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * η)
  linarith

/-- **An admissible upper list** (`M6.IsInitialParams`): one or two parameters at a common height in `[n⁻², J^{-10}]`, with real
parts within `A η`. -/
lemma isInitialParams_of {J A η : ℝ} {n : ℕ} {U : List ℂ} (hlen : U.length = 1 ∨ U.length = 2)
    (hη₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η) (hη₂ : η ≤ J ^ (-10 : ℝ)) (hη : 0 < η) (him : ∀ z ∈ U, z.im = η)
    (hre : ∀ z ∈ U, ∀ z' ∈ U, |z.re - z'.re| ≤ A * η) (hA : √(1 + A ^ 2 / 4) ≤ J ^ (0.005 : ℝ)) :
    M6.IsInitialParams J n U :=
  ⟨hlen, η, hη₁, hη₂, him, fun z hz z' hz' =>
    isAdmissibleSecondParam_of (him z hz) (him z' hz') hη (hre z hz z' hz') hA⟩

/-- The real reference is an entry. -/
lemma isRowsEntry_real {J E r ν₁ : ℝ} {n : ℕ} (hJ : 0 < J) : M13.IsRowsEntry J E r ν₁ n E 0 [(E : ℂ)] :=
  ⟨by rw [sub_self, abs_zero]; exact (Real.rpow_pos_of_pos hJ _).le, Or.inl ⟨rfl, rfl⟩⟩

/-- **A single upper parameter** `z` with `Im z = η ∈ [n⁻², J^{-10}]`, `|Re z - E| ≤ J^{-10}`, is an entry (energy `Re z`),
when `1 ≤ J^{0.005}`. -/
lemma isRowsEntry_single {J E r ν₁ η : ℝ} {n : ℕ} {z : ℂ} (hz : z.im = η) (hη : 0 < η)
    (hη₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η) (hη₂ : η ≤ J ^ (-10 : ℝ)) (hre : |z.re - E| ≤ J ^ (-10 : ℝ))
    (hJ : 1 ≤ J ^ (0.005 : ℝ)) : M13.IsRowsEntry J E r ν₁ n z.re η [z] := by
  refine ⟨hre, Or.inr ⟨hη₁, hη₂, fun w hw => ?_, ?_, Or.inl ⟨z, rfl, rfl⟩⟩⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact ⟨hz, hre⟩
  · refine isInitialParams_of (A := 0) (Or.inl rfl) hη₁ hη₂ hη (fun w hw => ?_) (fun w hw w' hw' => ?_) ?_
    · rw [List.mem_singleton] at hw
      rw [hw, hz]
    · rw [List.mem_singleton] at hw hw'
      rw [hw, hw', sub_self, abs_zero, zero_mul]
    · simpa using hJ

/-- **A pair of distinct upper parameters** at the height `η` with (18.1) for twice the real-part range is an entry
(energy `E`), when `|Re z_i - E| ≤ J^{-10}`, `η ≤ J^{-10}`, `n⁻² ≤ η` and `√(1 + 4J^{4ν₁}) ≤ J^{0.005}`. -/
lemma isRowsEntry_pair {J E r ν₁ η : ℝ} {n : ℕ} {z₁ z₂ : ℂ} (hz₁ : z₁.im = η) (hz₂ : z₂.im = η) (hη : 0 < η)
    (hne : z₁ ≠ z₂) (hη₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η) (hη₂ : η ≤ J ^ (-10 : ℝ)) (hre₁ : |z₁.re - E| ≤ J ^ (-10 : ℝ))
    (hre₂ : |z₂.re - E| ≤ J ^ (-10 : ℝ)) (hr : 0 < r) (hJ : 0 < J)
    (hsum : r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁) (hlo : J ^ (-ν₁) ≤ r ^ 2 * η) (hhi : r ^ 2 * η ≤ J ^ ν₁)
    (hA : √(1 + (4 * J ^ (2 * ν₁)) ^ 2 / 4) ≤ J ^ (0.005 : ℝ)) :
    M13.IsRowsEntry J E r ν₁ n E η [z₁, z₂] := by
  have hJ0 : 0 ≤ J ^ (-10 : ℝ) := (Real.rpow_pos_of_pos hJ _).le
  have hdiff : |z₁.re - z₂.re| ≤ 4 * J ^ (2 * ν₁) * η := by
    have h1 : |z₁.re - z₂.re| ≤ |z₁.re - E| + |z₂.re - E| := by
      have := abs_sub_le z₁.re E z₂.re
      rwa [abs_sub_comm E z₂.re] at this
    have hr2 : 0 < r ^ 2 := by positivity
    have h2 : |z₁.re - E| + |z₂.re - E| ≤ 2 * J ^ ν₁ / r ^ 2 := by
      rw [le_div_iff₀ hr2, mul_comm]
      exact hsum
    have h3 : 1 / r ^ 2 ≤ J ^ ν₁ * η := by
      rw [div_le_iff₀ hr2]
      have e : J ^ ν₁ * η * r ^ 2 = J ^ ν₁ * (r ^ 2 * η) := by ring
      rw [e]
      calc (1 : ℝ) = J ^ ν₁ * J ^ (-ν₁) := by rw [← Real.rpow_add hJ, add_neg_cancel, Real.rpow_zero]
        _ ≤ J ^ ν₁ * (r ^ 2 * η) := mul_le_mul_of_nonneg_left hlo (Real.rpow_pos_of_pos hJ _).le
    have e2 : J ^ (2 * ν₁) = J ^ ν₁ * J ^ ν₁ := by rw [← Real.rpow_add hJ]; ring_nf
    calc |z₁.re - z₂.re| ≤ 2 * J ^ ν₁ / r ^ 2 := h1.trans h2
      _ = 2 * J ^ ν₁ * (1 / r ^ 2) := by ring
      _ ≤ 2 * J ^ ν₁ * (J ^ ν₁ * η) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 4 * J ^ (2 * ν₁) * η := by rw [e2]; nlinarith [Real.rpow_pos_of_pos hJ ν₁]
  have hmem : ∀ z ∈ [z₁, z₂], z = z₁ ∨ z = z₂ := fun z hz => by simpa using hz
  refine ⟨by rw [sub_self, abs_zero]; exact hJ0, Or.inr ⟨hη₁, hη₂, fun w hw => ?_, ?_,
    Or.inr ⟨z₁, z₂, rfl, hne, rfl, hsum, hlo, hhi⟩⟩⟩
  · rcases hmem w hw with rfl | rfl
    · exact ⟨hz₁, hre₁⟩
    · exact ⟨hz₂, hre₂⟩
  · refine isInitialParams_of (Or.inr rfl) hη₁ hη₂ hη (fun w hw => ?_) (fun w hw w' hw' => ?_) hA
    · rcases hmem w hw with rfl | rfl
      · exact hz₁
      · exact hz₂
    · have h0 : 0 ≤ 4 * J ^ (2 * ν₁) * η := by positivity
      rcases hmem w hw with rfl | rfl <;> rcases hmem w' hw' with rfl | rfl
      · rw [sub_self, abs_zero]; exact h0
      · exact hdiff
      · rw [abs_sub_comm]; exact hdiff
      · rw [sub_self, abs_zero]; exact h0

/-- **The datum of an entry** (`IsDatumAtLevel`, the prescription of x.rows-event): for a cube of side `n ∈ [J^{90}, J^{B³}]`
with a grid of level `ℓ(J)`, an entry whose energy lies in `I₀ = [a₀, b₀] ⊂ (-2, 2)` has a datum at level `j`, with the empty
list at a real reference (`n⁻² ≤ J^{-10}`). -/
lemma isDatumAtLevel_entry {M : ℕ} {B Cbulk E r ν₁ E' η a₀ b₀ : ℝ} {j n : ℕ} {Λ : Finset (Fin 3 → ℤ)}
    {𝒢 : Finpartition Λ} {U : List ℂ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hC : 0 ≤ Cbulk) (hΛ : IsCubeOfSide Λ n)
    (hn : 1 ≤ n) (hn₁ : lengthJ M B j ^ (90 : ℝ) ≤ n) (hn₂ : (n : ℝ) ≤ lengthJ M B j ^ (B ^ 3))
    (hnJ : (n : ℝ) ^ (-2 : ℝ) ≤ lengthJ M B j ^ (-10 : ℝ)) (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) Λ 𝒢)
    (hE' : E' ∈ Set.Icc a₀ b₀) (hent : M13.IsRowsEntry (lengthJ M B j) E r ν₁ n E' η U) :
    IsDatumAtLevel (Set.Icc a₀ b₀) M B Cbulk j Λ n E' 𝒢 (if η = 0 then [] else U) := by
  have hp : Numbers.paramExp = 10 := rfl
  have hm : Numbers.minSideExp = 90 := rfl
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hJ0 : (0 : ℝ) ≤ lengthJ M B j ^ (-10 : ℝ) := hn0.le.trans hnJ
  refine ⟨hΛ, by rw [hm]; exact hn₁, hn₂, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc ha₀ hb₀ hC M j hE', h𝒢, ?_⟩
  rw [hp]
  obtain ⟨-, hcase⟩ := hent
  rcases hcase with ⟨rfl, -⟩ | ⟨hη₁, hη₂, hU, hinit, hkind⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_self 0)]
    exact ⟨by simp, _, hnJ, le_rfl, fun z hz => by simp at hz⟩
  · have hη0 : η ≠ 0 := (hn0.trans_le hη₁).ne'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hη0)]
    refine ⟨by rcases hinit.1 with h | h <;> omega, η, hη₁, hη₂, fun z hz => ⟨(hU z hz).1, ?_⟩⟩
    rcases hkind with ⟨z₀, rfl, rfl⟩ | ⟨z₁, z₂, -, -, rfl, -⟩
    · rw [List.mem_singleton] at hz
      rw [hz, sub_self, abs_zero]
      exact hJ0
    · exact (hU z hz).2

end QD.Rowslattice
