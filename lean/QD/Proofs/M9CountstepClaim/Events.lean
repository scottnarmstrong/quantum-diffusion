module

public import QD.Proofs.M9CountstepClaim.Large
public import QD.Proofs.M9CountstepClaim.Meas
public import QD.Proofs.M9CountstepClaim.Scale
public import QD.Defs.M8.Count

/-!
# `M9CountstepClaim`: the events of the two cases (proof of Proposition 14.1)

First case: the count event of Proposition 13.3 and the event of Lemma 14.8 are sets of matrices, moved between `H^Λ_1` and
`s_J^{-1/2} H^Λ_{s_J}` by the time-one law (§14.3); the matrix `Y` of Lemma 14.8 on the cube `Λ'` (in the first case
`n_obs` is the side of `Λ'`) is a starting estimate (13.5) with `K' = ℓ_in` and `η' = ε` ("the transport lemma
supplies the start"). The frame of Proposition 13.3 is carried to the compression to the prescribed sites, and the factor
`s_J^{-1/2} ≥ 1` raises the eigenvalues.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.M9CountstepClaim

/-- The time-one law moves both events: `P[Y ∉ N] ≤ P[SE(X) ∧ X ∉ N] + P[Y ∉ G]` when `G ⊆ SE` and `X`, `Y` have the same
law on measurable sets. -/
lemma prob_chain {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω) (X Y : Ω → α)
    (hlaw : ∀ B : Set α, MeasurableSet B → P {ω | Y ω ∈ B} = P {ω | X ω ∈ B}) {N G : Set α} (hN : MeasurableSet N)
    (hG : MeasurableSet G) (SE : α → Prop) (hGS : ∀ x ∈ G, SE x) :
    P {ω | Y ω ∉ N} ≤ P {ω | SE (X ω) ∧ X ω ∉ N} + P {ω | Y ω ∉ G} := by
  have h1 : P {ω | Y ω ∉ N} = P {ω | X ω ∉ N} := hlaw Nᶜ hN.compl
  have h2 : P {ω | Y ω ∉ G} = P {ω | X ω ∉ G} := hlaw Gᶜ hG.compl
  rw [h1, h2]
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hX : X ω ∈ G
  · exact Or.inl ⟨hGS _ hX, hω⟩
  · exact Or.inr hX

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conditions on the matrix `Y` of Lemma 14.8 (without the bound on the diagonal blocks). -/
def kSet (M : ℕ) (Q : Finset (Fin 3 → ℤ)) (c₁ c₂ R : ℝ) : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
  {Y | orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧ c₁ ≤ Y.trace.re ∧
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ c₂ ∧ (Y * Y).trace.re ≤ R}

lemma continuous_block (x y : Λ) : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => block Y x y :=
  continuous_pi fun a => continuous_pi fun b => (continuous_apply_apply (x, a) (y, b))

lemma isClosed_kSet (Q : Finset (Fin 3 → ℤ)) (c₁ c₂ R : ℝ) : IsClosed (kSet (Λ := Λ) M Q c₁ c₂ R) := by
  have hP : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => orbProjSet M Q * Y * orbProjSet M Q :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have htr : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => Y.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hsq : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 :=
    continuous_finsetSum _ fun x _ => ((Complex.continuous_re.comp (continuous_block x x).matrix_trace).pow 2)
  have hY2 : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (Y * Y).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_mul continuous_id).matrix_trace
  refine (isClosed_eq hP continuous_id).inter (QD.Lib.BranchRegularity.isClosed_posSemidef.inter
    ((isClosed_le continuous_const htr).inter ((isClosed_le hsq continuous_const).inter
      (isClosed_le hY2 continuous_const))))

lemma norm_entry_le_of_kSet {Q : Finset (Fin 3 → ℤ)} {c₁ c₂ R : ℝ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hY : Y ∈ kSet M Q c₁ c₂ R) (p q : Λ × Fin M) : ‖Y p q‖ ≤ √R := by
  obtain ⟨-, hpsd, -, -, hR⟩ := hY
  rw [trace_mul_self_re_eq hpsd.1] at hR
  have h1 : ‖Y p q‖ ^ 2 ≤ ∑ q', ‖Y p q'‖ ^ 2 :=
    Finset.single_le_sum (f := fun q' => ‖Y p q'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
  have h2 : ∑ q', ‖Y p q'‖ ^ 2 ≤ ∑ p', ∑ q', ‖Y p' q'‖ ^ 2 :=
    Finset.single_le_sum (f := fun p' => ∑ q', ‖Y p' q'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma measurableSet_goodSet_kSet (Q : Finset (Fin 3 → ℤ)) (z : ℂ) (L ε c₁ c₂ R : ℝ) :
    MeasurableSet (goodSet (orbProjSet M Q) z L ε (kSet (Λ := Λ) M Q c₁ c₂ R)) :=
  measurableSet_goodSet _ z L ε (isClosed_kSet Q c₁ c₂ R) fun _ hY p q => norm_entry_le_of_kSet hY p q

/-- The matrix `Y` of Lemma 14.8 on `Λ'` is a starting estimate (13.5) with `K' = ℓ_in`, `η' = ε`. -/
lemma startEstimate_of_mem {Q : Finset (Fin 3 → ℤ)} {z : ℂ} {L ε c₁ c₂ R ctr Ctr Θ : ℝ}
    {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : Z ∈ goodSet (orbProjSet M Q) z L ε (kSet M Q c₁ c₂ R))
    (hL1 : 1 ≤ L) (hLΘ : L ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ ctr / 100) (hc₁ : ctr * M * (Q.card : ℝ) ≤ c₁)
    (hc₂ : c₂ ≤ Ctr * (M : ℝ) ^ 2 * Q.card) (hR : R ≤ Ctr * ((M : ℝ) * Q.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ))) :
    M8.StartEstimate ctr Ctr Θ z.re z.im Q Z := by
  obtain ⟨Y, ⟨hPY, hpsd, h1, h2, h3⟩, hle⟩ := hZ
  have hz : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by rw [mul_comm]; exact Complex.re_add_im z
  refine ⟨L, ε, hL1, hLΘ, hε0, hε, Y, hPY, hpsd, ?_, hc₁.trans h1, h2.trans hc₂, h3.trans hR⟩
  rw [hz]
  exact hle

/-- The event of Lemma 14.8 puts the normalized matrix in the set of the first case. -/
lemma mem_goodSet_of_transport {Q : Finset (Fin 3 → ℤ)} {z : ℂ} {L ε c₁ c₂ R : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop} (h : ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
      ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent Z z) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - Y).PosSemidef ∧
      c₁ ≤ (Y.trace).re ∧
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ c₂ ∧
      ((Y * Y).trace).re ≤ R ∧ Pr Y) :
    Z ∈ goodSet (orbProjSet M Q) z L ε (kSet M Q c₁ c₂ R) := by
  obtain ⟨Y, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨Y, ⟨h1, h2, h4, h5, h6⟩, h3⟩

/-- A count, scaled by `c ≥ 0`, at a threshold `t ≤ cθ`. -/
lemma count_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {q : ℕ} (hq1 : 1 ≤ q)
    {θ t c : ℝ} (hc : 0 ≤ c) (ht : t ≤ c * θ) (hq : q ≤ eigCountAtLeast X θ) :
    q ≤ eigCountAtLeast ((c : ℂ) • X) t := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  refine count_transfer hcX hX hq1 hq fun V _ hV => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact posSemidef_smul_sub hc hV ht

lemma isHermitian_compress_im (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (I : Finset (Λ × Fin M)) :
    (compress (matImPart G) I).IsHermitian :=
  (QD.Lib.ImaginaryTools.isHermitian_matImPart G).submatrix _

/-- The count of the large case, moved to `c G` (`c = s_J^{-1/2} ≥ 0`). -/
lemma count_scale_im {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset Λ} {q : ℕ} (hq1 : 1 ≤ q) {θ t c : ℝ}
    (hc : 0 ≤ c) (ht : t ≤ c * θ) (hq : q ≤ eigCountAtLeast (compress (matImPart G) (orbitalsOf M A)) θ) :
    q ≤ eigCountAtLeast (compress (matImPart ((c : ℂ) • G)) (orbitalsOf M A)) t := by
  rw [matImPart_real_smul, compress_smul]
  exact count_scale (isHermitian_compress_im G _) hq1 hc ht hq

/-- The frame of Proposition 13.3 on the prescribed sites gives the count of the compression to these
sites. -/
lemma count_of_mem_countSet {𝒜 : Finset (Fin 3 → ℤ)} {A : Finset Λ} (hA : ∀ x : Λ, x.1 ∈ 𝒜 → x ∈ A) {z : ℂ} {q : ℕ}
    {θ t c : ℝ} (hc : 0 ≤ c) (ht : t ≤ c * θ) {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hY : Y ∈ countSet (orbProjSet M 𝒜) z q θ) :
    q ≤ eigCountAtLeast (compress (matImPart ((c : ℂ) • matResolvent Y z)) (orbitalsOf M A)) t := by
  obtain ⟨V, hPV, hV, hpos⟩ := hY
  set I : Finset (Λ × Fin M) := orbitalsOf M A with hI
  have hsupp : ∀ p ∉ I, ∀ j, V p j = 0 := by
    intro p hp j
    have hp' : p.1.1 ∉ 𝒜 := fun h => hp (by rw [hI, orbitalsOf, Finset.mem_product]; exact ⟨hA _ h, Finset.mem_univ _⟩)
    rw [← hPV, orbProjSet, Matrix.diagonal_mul, ite_eq_right_iff.2 (fun h => absurd h hp'), zero_mul]
  set V' : Matrix I (Fin q) ℂ := V.submatrix Subtype.val id with hV'
  have hV'1 : V'ᴴ * V' = 1 := by rw [hV', frame_restrict_one I V hsupp, hV]
  have hform : (V'ᴴ * compress (matImPart ((c : ℂ) • matResolvent Y z)) I * V' - (t : ℂ) • 1).PosSemidef := by
    rw [hV', frame_restrict I V hsupp, matImPart_real_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact posSemidef_smul_sub hc hpos ht
  exact count_of_isometry (isHermitian_compress_im _ I) V' hV'1 hform

end QD.M9CountstepClaim
