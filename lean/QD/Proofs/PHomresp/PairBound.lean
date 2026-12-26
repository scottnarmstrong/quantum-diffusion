module

public import QD.Proofs.PHomresp.BcSplit
public import QD.Proofs.PHomresp.Pointwise

/-!
# Proposition 16.3: the `Y`-part of the residual

"(16.31) bounds the `Y`-terms by `P J^{-c_av}`": the pairing of a test field with a field `F` is at most
`cn(p') cn(F)` (`norm_pair_le`), and `F = ∑ᵢ ψᵢ Yᵢ` with `Yᵢ` of cell averages at most `K` has
`cn(F)² ≤ 4 · 9 P² 2^{10}K²(1 + 2r)³` (`cn_sq_psiY_le`), so `‖yTerm‖ ≤ cn(p') √(36 P² 2^{10}K²(1 + 2r)³)` (`norm_yTerm_le`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp


variable {M : ℕ} {Λ : Finset Site}

/-- **Cauchy–Schwarz for the pairing of complex fields.** -/
lemma norm_pair_le (p' F : CField) : ‖∑ x ∈ Λ, ∑ c, conj (p' x c) * F x c‖ ≤ cn Λ p' * cn Λ F := by
  have h1 : ‖∑ x ∈ Λ, ∑ c, conj (p' x c) * F x c‖ ≤ ∑ xc ∈ Λ ×ˢ Finset.univ, ‖p' xc.1 xc.2‖ * ‖F xc.1 xc.2‖ := by
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun c _ => ?_))
    rw [norm_mul, Complex.norm_conj]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
  rw [cn, cn, Finset.sum_product, Finset.sum_product]

lemma boxRms_comp_le (Q : Finset Site) {κ : Type*} [Fintype κ] (Y : Site → κ → ℝ) (c : κ) :
    boxRms Q (fun x (_ : Unit) => Y x c) ≤ boxRms Q Y := by
  unfold boxRms
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _)))
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Finset.single_le_sum (f := fun k => Y x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)

/-- The square sum of `∑ᵢ ψᵢ Yᵢ`. -/
theorem cn_sq_psiY_le {P r K : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound 3 P Ψ) (hr : 0 < r) (Pt : Finpartition Λ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (Yl : Fin 3 → Site → Option (Fin 3) → ℝ)
    (hY : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (Yl i) ≤ K) :
    cn Λ (fun x c => ∑ i, psiD r Ψ i x * (Yl i x c : ℂ)) ^ 2 ≤ 4 * (P ^ 2 * 3 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3)) := by
  rw [cn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_comm]
  have hc : ∀ c, ∑ x ∈ Λ, ‖∑ i, psiD r Ψ i x * (Yl i x c : ℂ)‖ ^ 2 ≤
      P ^ 2 * 3 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := fun c => by
    have h := sum_norm_sq_le (a := P) (K := K) hr Pt hdiam (fun i x => Yl i x c)
      (fun i Q hQ => (boxRms_comp_le Q (Yl i) c).trans (hY i Q hQ))
      (F := fun x => ∑ i, psiD r Ψ i x * (Yl i x c : ℂ)) fun x _ => by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (norm_psiD_le hD hr i x) (abs_nonneg _)
    simpa using h
  calc ∑ c, ∑ x ∈ Λ, ‖∑ i, psiD r Ψ i x * (Yl i x c : ℂ)‖ ^ 2
      ≤ ∑ _c : Option (Fin 3), P ^ 2 * 3 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := Finset.sum_le_sum fun c _ => hc c
    _ = 4 * (P ^ 2 * 3 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        norm_num

/-- **The `Y`-part.** -/
theorem norm_yTerm_le {P r K : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound 3 P Ψ) (hr : 0 < r) (Pt : Finpartition Λ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (ω : Input M) (hY : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x => Y i (inputShift x ω)) ≤ K) (p' : CField) :
    ‖yTerm Λ r Ψ Y ω p'‖ ≤ cn Λ p' * √(4 * (P ^ 2 * 3 ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3))) := by
  refine (norm_pair_le p' _).trans (mul_le_mul_of_nonneg_left ?_ (cn_nonneg p'))
  rw [← Real.sqrt_sq (cn_nonneg _)]
  exact Real.sqrt_le_sqrt (cn_sq_psiY_le hD hr Pt hdiam (fun i x => Y i (inputShift x ω)) hY)

end QD.PHomresp
