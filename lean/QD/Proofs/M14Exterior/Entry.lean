module

public import QD.Proofs.M14Exterior.Column
public import QD.Lib.Resample
public import QD.Proofs.M14Exterior.EntrySchur

/-!
# Lemma 19.6, Step 4: the probability of a small column distance

Source: ("We condition on the minor and use only this necessary count on the minor"). The event
that the column `c` of the Gaussian matrix, outside the deleted coordinates `D ∋ c`, is within `ε` of a line in the quadratic
form of `Im G'`, while `Im G'` has a good eigenframe on `K`, has probability at most the bound of `measure_col_le`: resample
the column `c` (`measure_small_mixSet`), which leaves the minor and the line unchanged. The event is replaced by a measurable
one by taking the coefficient of the line from a dense sequence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.ImaginaryTools QD.Lib.MeasurableFrame QD.Lib.Resample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positions coupling the coordinate `c` to the coordinates outside `D`. -/
def colSet (D : Finset ι) (c : ι) : Finset (ι × ι) :=
  (Dᶜ ×ˢ {c}) ∪ ({c} ×ˢ Dᶜ)

lemma colSet_symm (D : Finset ι) (c : ι) : ∀ a b, (a, b) ∈ colSet D c → (b, a) ∈ colSet D c := by
  intro a b h
  simp only [colSet, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h ⊢
  tauto

lemma mixSet_minor {D : Finset ι} {c : ι} (hc : c ∈ D) (H' H : Matrix ι ι ℂ) :
    compress (mixSet (colSet D c) H' H) Dᶜ = compress H Dᶜ := by
  ext r s
  have hr : (r : ι) ∉ D := Finset.mem_compl.1 r.2
  have hs : (s : ι) ∉ D := Finset.mem_compl.1 s.2
  have hrc : (r : ι) ≠ c := fun e => hr (e ▸ hc)
  have hsc : (s : ι) ≠ c := fun e => hs (e ▸ hc)
  have hn : ((r : ι), (s : ι)) ∉ colSet D c := by
    simp only [colSet, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hsc h
    · exact hrc h
  simp [compress, rectBlock, mixSet, hn]

lemma mixSet_col {D : Finset ι} {c : ι} (H' H : Matrix ι ι ℂ) (r : (Dᶜ : Finset ι)) :
    mixSet (colSet D c) H' H r c = H' r c := by
  have hin : ((r : ι), c) ∈ colSet D c :=
    Finset.mem_union_left _ (Finset.mem_product.2 ⟨r.2, Finset.mem_singleton_self c⟩)
  simp [mixSet, hin]

lemma mixSet_other {D : Finset ι} {c d : ι} (hc : c ∈ D) (hdc : d ≠ c) (H' H : Matrix ι ι ℂ)
    (r : (Dᶜ : Finset ι)) : mixSet (colSet D c) H' H r d = H r d := by
  have hr : (r : ι) ∉ D := Finset.mem_compl.1 r.2
  have hrc : (r : ι) ≠ c := fun e => hr (e ▸ hc)
  have hn : ((r : ι), d) ∉ colSet D c := by
    simp only [colSet, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hdc h
    · exact hrc h
  simp [mixSet, hn]

/-- The resolvent of the minor depends measurably on the matrix. -/
lemma measurable_minorResolvent (D : Finset ι) (z : ℂ) :
    Measurable fun H : Matrix ι ι ℂ => matResolvent (compress H Dᶜ) z := by
  have hc : Measurable fun H : Matrix ι ι ℂ => compress H Dᶜ :=
    measurable_matrix fun a b => measurable_entry measurable_id (a : ι) (b : ι)
  exact measurable_inv (F := fun H => compress H Dᶜ - z • 1)
    (measurable_matrix fun a b => (measurable_entry hc a b).sub_const _)

omit [DecidableEq ι] in
lemma continuous_qf {κ : Type*} [Fintype κ] : Continuous fun p : Matrix κ κ ℂ × (κ → ℂ) => qf p.1 p.2 := by
  unfold qf
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  fun_prop

/-- A good eigenframe of `Im G'` on `K`: `m` orthonormal eigenvectors with eigenvalues at least `τ`. -/
def FrameOK (D : Finset ι) (K : Finset (Dᶜ : Finset ι)) (z : ℂ) (τ : ℝ) (m : ℕ) (H : Matrix ι ι ℂ) : Prop :=
  ∃ F : Matrix K (Fin m) ℂ, Fᴴ * F = 1 ∧ ∃ dv : Fin m → ℝ, (∀ i, τ ≤ dv i) ∧
    compress (matImPart (matResolvent (compress H Dᶜ) z)) K * F = F * Matrix.diagonal fun i => (dv i : ℂ)

/-- **The column event.** Here `hd` gives the line (a column other than `c`, or zero); it must not depend on the
column `c`. -/
lemma measure_colEvent_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) {c : ι} {D : Finset ι} (hc : c ∈ D)
    (K : Finset (Dᶜ : Finset ι)) {s₀ : ℝ} (hs₀ : 0 < s₀) (hsd : ∀ r ∈ K, s₀ ≤ sd r c) {m : ℕ} (hm : 2 ≤ m)
    {z : ℂ} (hz : 0 < z.im) {τ : ℝ} (hτ : 0 < τ) (hd : Matrix ι ι ℂ → (Dᶜ : Finset ι) → ℂ) (hdm : Measurable hd)
    (hdmix : ∀ H' H, hd (mixSet (colSet D c) H' H) = hd H) {ε : ℝ} (hε : 0 ≤ ε) :
    gaussMatLaw sd {H | H.IsHermitian ∧ FrameOK D K z τ m H ∧
      ∃ t : ℂ, qf (matImPart (matResolvent (compress H Dᶜ) z)) (fun r => H r c + t * hd H r) < ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / ((m - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (m - 1)) := by
  classical
  set β := ENNReal.ofReal ((Real.exp 1 * ε / ((m - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (m - 1)) with hβ
  set u := TopologicalSpace.denseSeq ℂ with hu
  have hdense : DenseRange u := TopologicalSpace.denseRange_denseSeq ℂ
  set Q : Matrix ι ι ℂ → ℂ → ℝ := fun H t =>
    qf (matImPart (matResolvent (compress H Dᶜ) z)) (fun r => H r c + t * hd H r) with hQ
  set Bad : Set (Matrix ι ι ℂ) := ⋃ n, {H | Q H (u n) < ε} with hBad
  have hBadm : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun n => measurableSet_lt ?_ measurable_const
    have hA : Measurable fun H : Matrix ι ι ℂ => matImPart (matResolvent (compress H Dᶜ) z) := by
      have hR := measurable_minorResolvent (ι := ι) D z
      refine measurable_matrix fun a b => ?_
      simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      exact ((measurable_entry hR a b).sub (continuous_star.measurable.comp (measurable_entry hR b a))).const_mul _
    have hw : Measurable fun H : Matrix ι ι ℂ => fun r : (Dᶜ : Finset ι) => H r c + u n * hd H r := by
      refine Measurable.of_eval fun r => ?_
      exact (measurable_entry measurable_id (r : ι) c).add (((measurable_pi_apply r).comp hdm).const_mul _)
    exact continuous_qf.measurable.comp (hA.prodMk hw)
  refine le_trans (measure_mono ?_) (measure_small_mixSet sd (colSet_symm D c) hBadm β)
  rintro H ⟨hH, ⟨F, hF, dv, hdv, hAF⟩, t, ht⟩
  have hHc : (compress H Dᶜ).IsHermitian := by
    rw [compress_eq]
    simpa [Matrix.mul_assoc] using Matrix.isHermitian_conjTranspose_mul_mul (incl (Dᶜ : Finset ι)) hH
  set G' := matResolvent (compress H Dᶜ) z with hG'
  set B : Matrix (Dᶜ : Finset ι) (Dᶜ : Finset ι) ℂ := ((Real.sqrt z.im : ℝ) : ℂ) • G' with hB
  have hIm : matImPart G' = Bᴴ * B := by
    have h := (matImPart_resolvent hHc hz).1
    rw [hG', matResolvent, h, hB, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hz.le]
  have hqf : ∀ w, qf (matImPart G') w = ∑ i, ‖(B *ᵥ w) i‖ ^ 2 := by
    intro w
    have h := (matImPart_resolvent hHc hz).1
    rw [hG', matResolvent, h, qf_imz_mul, hB]
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hz.le, ← Finset.mul_sum]
    rfl
  refine ⟨?_, ?_⟩
  · -- the conditional probability given the minor
    refine le_trans (measure_mono ?_)
      (measure_col_le hGB sd hc B K hs₀ hsd hm F hF dv hτ hdv (hIm ▸ hAF) (hd H) hε)
    intro H' hH'
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hH'
    refine ⟨u n, ?_⟩
    have hn' : Q (mixSet (colSet D c) H' H) (u n) < ε := hn
    simp only [hQ, mixSet_minor hc, hdmix] at hn'
    rw [← hG', hqf] at hn'
    simpa only [mixSet_col] using hn'
  · -- the event itself is in the measurable event
    have hopen : IsOpen {t : ℂ | Q H t < ε} := by
      refine isOpen_lt ?_ continuous_const
      have hw : Continuous fun t : ℂ => fun r : (Dᶜ : Finset ι) => H r c + t * hd H r :=
        continuous_pi fun r => continuous_const.add (continuous_id.mul continuous_const)
      exact continuous_qf.comp (continuous_const.prodMk hw)
    obtain ⟨n, hn⟩ := hdense.exists_mem_open hopen ⟨t, ht⟩
    exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- **An off-diagonal entry of the resolvent is rarely large.** -/
lemma measure_offEntry_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) {a b : ι} (hab : a ≠ b)
    (Ka Kb : Finset (({a, b} : Finset ι)ᶜ : Finset ι)) {s₀ : ℝ} (hs₀ : 0 < s₀) (hsa : ∀ r ∈ Ka, s₀ ≤ sd r a)
    (hsb : ∀ r ∈ Kb, s₀ ≤ sd r b) {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : 0 < z.im) {τ : ℝ} (hτ : 0 < τ) {L : ℝ}
    (hL : 0 < L) :
    gaussMatLaw sd {H | H.IsHermitian ∧ L < ‖matResolvent H z a b‖ ∧ FrameOK {a, b} Ka z τ m H ∧
      FrameOK {a, b} Kb z τ m H} ≤
      2 * ENNReal.ofReal ((Real.exp 1 * (1 / L) / ((m - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (m - 1)) := by
  have haD : a ∈ ({a, b} : Finset ι) := Finset.mem_insert_self a {b}
  have hbD : b ∈ ({a, b} : Finset ι) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hε : (0 : ℝ) ≤ 1 / L := by positivity
  have hcol : ∀ d : ι, Measurable fun H : Matrix ι ι ℂ => fun r : (({a, b} : Finset ι)ᶜ : Finset ι) => H r d := fun d =>
    Measurable.of_eval fun r => measurable_entry measurable_id (r : ι) d
  have hE1 := measure_colEvent_le hGB sd haD Ka hs₀ hsa hm hz hτ (fun H r => H r b) (hcol b)
    (fun H' H => funext fun r => mixSet_other haD (Ne.symm hab) H' H r) hε
  have hE2 := measure_colEvent_le hGB sd hbD Kb hs₀ hsb hm hz hτ (fun H r => H r a) (hcol a)
    (fun H' H => funext fun r => mixSet_other hbD hab H' H r) hε
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add hE1 hE2).trans_eq (two_mul _).symm))
  rintro H ⟨hH, hG, hFa, hFb⟩
  obtain ⟨c, d, hcd, t, ht⟩ := qf_col_lt hH hz hab hL hG
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hH, hFa, t, ht⟩
  · exact Or.inr ⟨hH, hFb, t, ht⟩

/-- **A diagonal entry of the resolvent is rarely large.** -/
lemma measure_diagEntry_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) (a : ι)
    (Ka : Finset (({a} : Finset ι)ᶜ : Finset ι)) {s₀ : ℝ} (hs₀ : 0 < s₀) (hsa : ∀ r ∈ Ka, s₀ ≤ sd r a) {m : ℕ}
    (hm : 2 ≤ m) {z : ℂ} (hz : 0 < z.im) {τ : ℝ} (hτ : 0 < τ) {L : ℝ} (hL : 0 < L) :
    gaussMatLaw sd {H | H.IsHermitian ∧ L < ‖matResolvent H z a a‖ ∧ FrameOK {a} Ka z τ m H} ≤
      ENNReal.ofReal ((Real.exp 1 * (1 / L) / ((m - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (m - 1)) := by
  have haD : a ∈ ({a} : Finset ι) := Finset.mem_singleton_self a
  have hε : (0 : ℝ) ≤ 1 / L := by positivity
  refine le_trans (measure_mono ?_) (measure_colEvent_le hGB sd haD Ka hs₀ hsa hm hz hτ (fun _ _ => 0)
    measurable_const (fun _ _ => rfl) hε)
  rintro H ⟨hH, hG, hFa⟩
  refine ⟨hH, hFa, 0, ?_⟩
  simpa using qf_diag_lt hH hz a hL hG

end QD.M14Exterior
