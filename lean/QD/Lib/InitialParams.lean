module

public import QD.Defs.M6.Initial

/-!
# Library: one upper parameter at a height between `n^{-2}` and `J^{-10}`
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.Lib.InitialParams

lemma isInitialParams_singleton {J E η : ℝ} {n : ℕ} (hJ : 1 ≤ J) (hη : 0 ≤ η) (h1 : (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (h2 : η ≤ J ^ (-10 : ℝ)) : M6.IsInitialParams J n [⟨E, η⟩] := by
  refine ⟨Or.inl rfl, η, h1, h2, fun z hz => ?_, fun z hz z' hz' => ?_⟩
  · rw [List.mem_singleton.1 hz]
  · rw [List.mem_singleton.1 hz, List.mem_singleton.1 hz']
    refine ⟨rfl, ?_⟩
    have e : ((⟨E, η⟩ : ℂ) - conj (⟨E, η⟩ : ℂ)) / (2 * Complex.I) = (η : ℂ) := by
      rw [Complex.sub_conj]
      push_cast
      field_simp
    rw [e, Complex.norm_real, Real.norm_of_nonneg hη]
    exact le_mul_of_one_le_left hη (Real.one_le_rpow hJ (by norm_num))

end QD.Lib.InitialParams
