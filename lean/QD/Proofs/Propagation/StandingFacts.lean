module

public import QD.Proofs.Propagation.Frame
public import QD.Lib.Box

/-!
# Proposition 11.1: consequences of the standing hypotheses

§11. The cube is a box (`n ≥ J^{90} ≥ 1`); `0 ≤ η ≤ 1` and every parameter has imaginary
part `η`; `s_J ≤ s_fin ≤ 1` with `s_fin < 1` at `η = 0`; `1 - s ≤ J^{-2}` after `s_J`; `|Re z| ≤ max(|a|, |b|) < 2`.
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

namespace Standing

variable (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
include hst

lemma two_le : 2 ≤ J := hst.setup.1

lemma one_le_n : 1 ≤ n := by
  have h := hst.setup.2.2.2.1
  have h2 : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow (by linarith [hst.two_le]) (by norm_num)
  exact_mod_cast h2.trans h

lemma isBox : IsBox Λ := by
  obtain ⟨a₀, rfl⟩ := hst.cube
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast hst.one_le_n
  exact ⟨fun i => a₀ i + 1, fun i => a₀ i + n, fun i => by simp only; omega, rfl⟩

lemma eta_nonneg : 0 ≤ η := by
  rcases hst.params with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ge
  · exact h.le

lemma im_eq : ∀ z ∈ U, z.im = η := by
  rcases hst.params with ⟨rfl, E, rfl⟩ | ⟨-, -, h⟩
  · intro z hz
    rw [List.mem_singleton] at hz
    simp [hz]
  · exact h

lemma eta_le : η ≤ J ^ (-10 : ℝ) := by
  rcases hst.params with ⟨rfl, -⟩ | ⟨-, ⟨hlen, η', -, hη', hU, -⟩, hU'⟩
  · exact (Real.rpow_pos_of_pos (by linarith [hst.two_le]) _).le
  · obtain ⟨z, hz⟩ : ∃ z, z ∈ U := List.exists_mem_of_length_pos (by omega)
    rw [← hU' z hz, hU z hz]
    exact hη'

lemma eta_le_one : η ≤ 1 := by
  refine hst.eta_le.trans ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hst.two_le]) (by norm_num)

lemma sF_le_one : (sF : ℝ) ≤ 1 := by
  rw [hst.timeF, M7.finalTime]
  split_ifs
  · have : (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
    linarith
  · exact le_rfl

lemma sF_lt_one (h0 : η = 0) : (sF : ℝ) < 1 := by
  rw [hst.timeF, M7.finalTime, ite_eq_left_iff.2 (fun h => absurd h0 h)]
  have : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hst.one_le_n) _
  linarith

lemma re_abs_le : ∀ z ∈ U, |z.re| ≤ max |B.a| |B.b| := by
  intro z hz
  obtain ⟨h1, h2⟩ := hst.re z hz
  rw [abs_le]
  constructor
  · have := neg_abs_le B.a
    have := le_max_left |B.a| |B.b|
    linarith
  · have := le_abs_self B.b
    have := le_max_right |B.a| |B.b|
    linarith

lemma pos_of_le {s : ℝ} (hs : s ≤ sF) : 0 < 1 - s + η := by
  rcases hst.eta_nonneg.eq_or_lt with h0 | h0
  · have := hst.sF_lt_one h0.symm
    rw [← h0]
    linarith
  · linarith [hst.sF_le_one]

lemma one_sub_le {s : ℝ} (hs : (sJ : ℝ) ≤ s) : 1 - s ≤ J ^ (-2 : ℝ) := by
  have := hst.timeJ
  rw [timeOf] at this
  linarith

lemma one_le_R : 1 ≤ J ^ ν₀ := Real.one_le_rpow (by linarith [hst.two_le]) hst.setup.2.1.le

lemma log_le_R : Real.log (n + M) ≤ J ^ ν₀ := (le_max_right _ _).trans hst.setup.2.2.2.2

omit hst in
lemma max_abs_lt_two : max |B.a| |B.b| < 2 := by
  have := B.ha
  have := B.hab
  have := B.hb
  rw [max_lt_iff, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Standing

/-- The bulk margin `(4 - A²)/64`, `A = max(|a|, |b|)`, of the semicircle values on `I`. -/
noncomputable def bulkC (B : Base) : ℝ := (4 - max |B.a| |B.b| ^ 2) / 64

lemma bulkC_pos (B : Base) : 0 < bulkC B := by
  have h := Standing.max_abs_lt_two (B := B)
  have h0 : 0 ≤ max |B.a| |B.b| := (abs_nonneg _).trans (le_max_left _ _)
  unfold bulkC
  nlinarith

lemma bulkC_le (B : Base) : bulkC B ≤ 1 / 16 := by
  unfold bulkC
  nlinarith [sq_nonneg (max |B.a| |B.b|)]

end QD.Propagation
