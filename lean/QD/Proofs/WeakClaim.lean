module

public import QD.Statements.M11.WeakClaim
public import QD.Statements.M11.M11Form
public import QD.Statements.M11.M11Reconstruction
public import QD.Statements.M11.EllipticClaim
public import QD.Proofs.WeakClaim.Core
public import QD.Proofs.WeakClaim.Equation
public import QD.Lib.AdmissibleLength
public import QD.Lib.BulkInterval

/-!
# Proof of the claim `WeakClaim` (§16.3, the weak equation (16.16))

On the event of Lemma 16.5 the minimum of `B^Λ` over the splits `u = v + Jw` is `τ⟨u, 𝒞_su⟩` and `B^Λ` is coercive
(claim `EllipticClaim`), so the minimizing split is unique and linear in `u`, it is characterized by testing with `u' = 0`, and
the
weak equation at it is the cube equation. The claim `EllipticClaim` states the bounds for `B^Λ` at energies in `I_sym`; a datum
allows `E ∈ I_j`, which lies in the `I_sym` of a larger compact interval once `M` is large, so the claim is used for that one.
-/

public section

open scoped Matrix

open Filter

namespace QD.WeakClaim

open QD.Lib.Cplx

/-- The energies of a datum at level `j` for `I = [lo, hi]` are energies of `I_sym` for the larger interval `[-h, h]`,
`h = max(|lo|, |hi|)/2 + 1`, once the enlargement of the bulk interval is at most `(2 - max(|lo|, |hi|))/4`. -/
lemma mem_intervalSym_wide {lo hi E B Cbulk m : ℝ} {M j n : ℕ} {Λ : Finset Site} {𝒢 : Finpartition Λ}
    (hlohi : lo ≤ hi) (hm : m = max |lo| |hi|) (hC : 0 ≤ Cbulk)
    (hsmall : bulkEnlargement M B Cbulk j ≤ (2 - m) / 4)
    (hd : IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 []) :
    E ∈ intervalSym (Set.Icc (-(m / 2 + 1)) (m / 2 + 1)) ∧
      IsDatumAtLevel (Set.Icc (-(m / 2 + 1)) (m / 2 + 1)) M B Cbulk j Λ n E 𝒢 [] := by
  obtain ⟨h1, h2, h3, hE, h4⟩ := hd
  have hm0 : 0 ≤ m := hm ▸ (abs_nonneg lo).trans (le_max_left _ _)
  have habs : |E| ≤ 1 + m / 2 + bulkEnlargement M B Cbulk j :=
    QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hlohi (fun x hx => hm ▸ abs_le_max_abs_abs hx.1 hx.2) hE
  set h := m / 2 + 1 with hh
  have h0 : 0 ≤ h := by linarith only [hm0, hh]
  have hsup : h ≤ sSup ((fun x : ℝ => |x|) '' Set.Icc (-h) h) := by
    refine le_csSup ⟨h, ?_⟩ ⟨h, ⟨by linarith only [h0], le_rfl⟩, abs_of_nonneg h0⟩
    rintro y ⟨x, hx, rfl⟩
    exact abs_le.2 hx
  have hsym : |E| ≤ bBulk (Set.Icc (-h) h) := by
    unfold bBulk
    linarith only [habs, hsmall, hsup, hh]
  have henl : 0 ≤ bulkEnlargement M B Cbulk j := by
    refine mul_nonneg hC (tsum_nonneg fun i => Real.rpow_nonneg ?_ _)
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  obtain ⟨e1, e2⟩ := abs_le.1 hsym
  refine ⟨⟨e1, e2⟩, h1, h2, h3, ?_, h4⟩
  exact ⟨by linarith only [e1, henl], by linarith only [e2, henl]⟩

/-- The enlargement of the bulk intervals is small at every level once `M` is large. -/
lemma eventually_bulkEnlargement_le {B Cbulk ε : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ j, bulkEnlargement M B Cbulk j ≤ ε := by
  set r : ℕ → ℝ := fun M => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) with hr
  have h : Tendsto r atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop))
  have h' : Tendsto (fun M => Cbulk * (2 * r M)) atTop (nhds (Cbulk * (2 * 0))) := (h.const_mul 2).const_mul Cbulk
  rw [mul_zero, mul_zero] at h'
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), h'.eventually (ge_mem_nhds hε)]
    with M h1 h2 j
  exact (QD.Lib.BulkInterval.bulkEnlargement_le hB hC j h1).trans h2

/-- **Claim `WeakClaim`**. -/
theorem proof : QD.M11Form.Stmt → QD.M11Reconstruction.Stmt → QD.EllipticClaim.Stmt → QD.EnergySplitClaim.Stmt →
    QD.MeansClaim.Stmt → QD.WeakClaim.Stmt := by
  intro hF _ hEl hS hM cstar hc0 hc1 lo hi hlo hlohi hhi
  set m := max |lo| |hi| with hm
  have hm0 : 0 ≤ m := (abs_nonneg lo).trans (le_max_left _ _)
  have hm2 : m < 2 := max_lt (abs_lt.2 ⟨hlo, hlohi.trans_lt hhi⟩) (abs_lt.2 ⟨hlo.trans_le hlohi, hhi⟩)
  obtain ⟨Cpr₁, Cbulk₁, hF⟩ := hF cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨Cpr₂, Cbulk₂, hEl⟩ := hEl cstar hc0 hc1 (-(m / 2 + 1)) (m / 2 + 1) (by linarith only [hm2])
    (by linarith only [hm0]) (by linarith only [hm2])
  refine ⟨max Cpr₁ Cpr₂, max (max Cbulk₁ Cbulk₂) 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hC0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCbulk
  have hCb := (le_max_left _ _).trans hCbulk
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₁, q₁, m₁, hF⟩ :=
    hF Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCb)
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Cemp₂, q₂, m₂, hEl⟩ :=
    hEl Cpr Cbulk ((le_max_right _ _).trans hCpr) ((le_max_right _ _).trans hCb)
  refine ⟨min ν₁ ν₂, min γ₁ γ₂, lt_min hν₁ hν₂, lt_min hγ₁ hγ₂, fun a b c => max (Cemp₁ a b c) (Cemp₂ a b c),
    fun x => max (q₁ x) (q₂ x), fun x => max (m₁ x) (m₂ x),
    fun p hp i1 i2 i3 i4 hνp hγp Cemp hCemp hq hqm hmm => ?_⟩
  obtain ⟨CG₁, hF⟩ := hF p hp i1 i2 i3 i4 (hνp.trans (min_le_left _ _)) (hγp.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hmm)
  obtain ⟨CG₂, hEl⟩ := hEl p hp i1 i2 i3 i4 (hνp.trans (min_le_right _ _)) (hγp.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans hCemp) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hmm)
  intro ν₀ q₀ B γ₃
  refine ⟨max CG₁ CG₂, fun CG hCG => ?_⟩
  obtain ⟨_, MF, hF⟩ := hF CG ((le_max_left _ _).trans hCG)
  obtain ⟨_, ME, hEl⟩ := hEl CG ((le_max_right _ _).trans hCG)
  have hB2 : 2 ≤ p.B := by
    have h := hp
    obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := h
    have h : 1000 * p.b₃ < p.B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBmax
    linarith only [h, hb₃]
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (eventually_bulkEnlargement_le hB2 hC0 (ε := (2 - m) / 4)
    (by linarith only [hm2]))
  refine ⟨max M₁ (max MF ME), fun M hMge cf hlow hdeg j E a₀ n 𝒢 hd a e ha0 ha he0 he H' hgood => ?_⟩
  intro J Λ S τ g hg G 𝒬 T Cs pOf Bre Bim b Bc IsSplit IsMinSplit
  have hJ : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  obtain ⟨hE, hd'⟩ := mem_intervalSym_wide hlohi hm hC0
    (hM₁ M ((le_max_left _ _).trans hMge) j) hd
  have hform := hF M ((le_max_left _ _).trans ((le_max_right _ _).trans hMge)) cf hlow hdeg j n (cube a₀ n) E 𝒢 hd a e
    ha0 ha he0 he H' hgood g hg
  obtain ⟨h1, h2, -, -, -, -, -, hunit, -⟩ := hform
  have hco := (hEl M ((le_max_right _ _).trans ((le_max_right _ _).trans hMge)) E hE j).2 cf hlow hdeg a₀ n 𝒢 hd' a e
    ha0 ha he0 he H' hgood g hg
  obtain ⟨H, L, hB, hEL, htest, hmin, hpair⟩ := exists_split_cube hS hM hc0 hc1 hlow hdeg a₀ n hJ E H' g _ rfl h1 h2
    fun q => (hco q).1
  -- complex fields as vectors on the sites of `v` and of `w`
  have hBre : ∀ v w, Bre (pOf v w) = pairField Λ (Complex.re ∘ Sum.elim v w) := by
    intro v w
    funext x c
    rcases c with _ | i
    · change (siteValue w x).re = siteValue (fun z => (w z).re) x
      unfold siteValue
      split_ifs <;> simp
    · change (if x ∈ Λ ∧ x + coordVec i ∈ Λ then siteValue v (x + coordVec i) - siteValue v x else 0).re =
        if x ∈ Λ ∧ x + coordVec i ∈ Λ then
          siteValue (fun z => (v z).re) (x + coordVec i) - siteValue (fun z => (v z).re) x else 0
      unfold siteValue
      split_ifs <;> simp
  have hBim : ∀ v w, Bim (pOf v w) = pairField Λ (Complex.im ∘ Sum.elim v w) := by
    intro v w
    funext x c
    rcases c with _ | i
    · change (siteValue w x).im = siteValue (fun z => (w z).im) x
      unfold siteValue
      split_ifs <;> simp
    · change (if x ∈ Λ ∧ x + coordVec i ∈ Λ then siteValue v (x + coordVec i) - siteValue v x else 0).im =
        if x ∈ Λ ∧ x + coordVec i ∈ Λ then
          siteValue (fun z => (v z).im) (x + coordVec i) - siteValue (fun z => (v z).im) x else 0
      unfold siteValue
      split_ifs <;> simp
  have hBc : ∀ v' w' v w, Bc (pOf v' w') (pOf v w) = star (Sum.elim v' w') ⬝ᵥ (cplx H *ᵥ Sum.elim v w) := by
    intro v' w' v w
    rw [star_dot_cplx]
    simp only [Bc, b, hBre, hBim]
    rw [hB, hB, hB, hB]
  exact ⟨hunit, of_minSplit H L pOf Bc hBc hEL htest hmin hpair⟩

end QD.WeakClaim
