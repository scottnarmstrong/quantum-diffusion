module

public import QD.Defs.Model.Hamiltonian

/-!
# Proposition 19.4: the union bound

The failure probability is at most that of the cut event, plus the events of Proposition 15.2 at
the `|𝖢⁺|` sources, plus those of Lemma 19.9 at the mesh energies; this is `O(L^{-D})`.
-/

@[expose] public section

open MeasureTheory

namespace QD.Shellbounds

/-- **The union bound** over the cut event, the sources and the mesh energies. -/
lemma measure_le_of_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A S0 : Set Ω} {S1 : Site → Set Ω}
    {S2 : ℝ → Set Ω} (Ps : Finset Site) (mesh : Finset ℝ) {a0 a1 a2 : ℝ}
    (h0 : μ S0 ≤ ENNReal.ofReal a0) (h1 : ∀ x ∈ Ps, μ (S1 x) ≤ ENNReal.ofReal a1)
    (h2 : ∀ E ∈ mesh, μ (S2 E) ≤ ENNReal.ofReal a2)
    (hA : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ S0 ∨ (∃ x ∈ Ps, ω ∈ S1 x) ∨ ∃ E ∈ mesh, ω ∈ S2 E) :
    μ A ≤ ENNReal.ofReal a0 + ENNReal.ofReal (Ps.card * a1) + ENNReal.ofReal (mesh.card * a2) := by
  have hsub : A ≤ᵐ[μ] (S0 ∪ (⋃ x ∈ Ps, S1 x) ∪ ⋃ E ∈ mesh, S2 E : Set Ω) := by
    filter_upwards [hA] with ω hω hωA
    rcases hω hωA with h | ⟨x, hx, h⟩ | ⟨E, hE, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Set.mem_biUnion hx h))
    · exact Or.inr (Set.mem_biUnion hE h)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add h0 ?_)) ?_))
  · refine (measure_biUnion_finset_le Ps S1).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · refine (measure_biUnion_finset_le mesh S2).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The total failure** is at most `C L^{-D}`. -/
lemma total_le {L D κ Cb Ct cP cM a' b' : ℝ} (hL : 1 ≤ L) (hcP : cP ≤ κ) (hcP0 : 0 ≤ cP) (hcM0 : 0 ≤ cM)
    (hcM : cM ≤ (b' - a') / L ^ (-30 : ℝ) + 2) :
    ENNReal.ofReal (L ^ (-D)) + ENNReal.ofReal (cP * (|Cb| * L ^ (-D))) + ENNReal.ofReal (cM * (|Ct| * L ^ (-(D + 30)))) ≤
      ENNReal.ofReal ((1 + κ * |Cb| + (b' - a' + 2) * |Ct|) * L ^ (-D)) := by
  have hL0 : 0 < L := by linarith
  have hD := Real.rpow_pos_of_pos hL0 (-D)
  have h30 := Real.rpow_pos_of_pos hL0 (-30)
  have h30' : L ^ (-30 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hsplit : L ^ (-(D + 30)) = L ^ (-30 : ℝ) * L ^ (-D) := by rw [← Real.rpow_add hL0]; ring_nf
  have hCb := abs_nonneg Cb
  have hCt := abs_nonneg Ct
  rw [← ENNReal.ofReal_add hD.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : cP * (|Cb| * L ^ (-D)) ≤ κ * |Cb| * L ^ (-D) := by
    have := mul_le_mul_of_nonneg_right hcP (mul_nonneg hCb hD.le)
    linarith
  have h2 : cM * L ^ (-30 : ℝ) ≤ b' - a' + 2 := by
    have h3 := mul_le_mul_of_nonneg_right hcM h30.le
    rw [add_mul, div_mul_cancel₀ _ h30.ne'] at h3
    linarith
  have h4 : cM * (|Ct| * L ^ (-(D + 30))) = (cM * L ^ (-30 : ℝ)) * |Ct| * L ^ (-D) := by rw [hsplit]; ring
  have h5 : (cM * L ^ (-30 : ℝ)) * |Ct| * L ^ (-D) ≤ (b' - a' + 2) * |Ct| * L ^ (-D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCt) hD.le
  nlinarith

end QD.Shellbounds
