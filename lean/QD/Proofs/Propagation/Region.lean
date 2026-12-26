module

public import QD.Proofs.Propagation.Subseq
public import QD.Proofs.Propagation.State
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchMeasurable

/-!
# Proposition 11.1: the closed set of the common stop

Source: (the common stop `σ`; "every inequality that could cause an exit is strict"). The conditions
of the stop at a state `(t, H, H₀)` are: `t ∈ [s_J, s_fin]`, `H` and `H₀` Hermitian, and branches `g` at `(t, H)` and `g₀` at
`(s_J, H₀)` for every parameter `z ∈ U`, with the bounds of the evolution (Definition 8.9), and further conditions `Q` on
`(t, H, H₀, g, g₀)`. The set is closed as soon as `Q` passes to limits along convergent states and branches
(`isClosed_region`): one subsequence makes the branches converge for all parameters (`exists_branch_limit_list`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The value `m(z)` of the statement: `msc(z)` above the axis, the boundary value on it. -/
noncomputable def mscOf (z : ℂ) : ℂ := if 0 < z.im then scStieltjes z else mscBoundary z.re

/-- Branches of Proposition 5.1 for every parameter of `U` at `(t, H)`, with the bounds of the evolution.
-/
def CoreAt (S : Matrix Λ Λ ℝ) (U : List ℂ) (η : ℝ) (n : ℕ) (R ε₂ t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℂ → Λ → ℂ) : Prop :=
  ∀ z ∈ U, M4.IsStabilityBranch H S t z (g z) ∧
    M4.EvolutionCore S t η (mscOf z) n R ε₂ (shiftedResolvent H S t z (g z)) (g z)

/-- The set of the common stop, with further conditions `Q t H H₀ g g₀`. -/
def region (S : Matrix Λ Λ ℝ) (U : List ℂ) (η : ℝ) (n : ℕ) (R ε₂ sJ sF : ℝ)
    (Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → (ℂ → Λ → ℂ) → Prop) :
    Set (State (Λ × Fin M)) :=
  {x | sJ ≤ x.1 ∧ x.1 ≤ sF ∧ Matrix.IsHermitian (x.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
    Matrix.IsHermitian (x.2.2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
    ∃ g g₀ : ℂ → Λ → ℂ, CoreAt S U η n R ε₂ x.1 x.2.1 g ∧ CoreAt S U η n R ε₂ sJ x.2.2 g₀ ∧ Q x.1 x.2.1 x.2.2 g g₀}

/-- Branch limits from the bounds of the evolution, for a sequence of times in `[0, 1]` (`< 1` at `η = 0`). -/
theorem exists_coreAt_limit {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {U : List ℂ} {η δ ε₂ R : ℝ} {n : ℕ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ) (hε : 2 * ε₂ < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t)) (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1)
    {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H))
    (hHerm : H.IsHermitian) {gn : ℕ → ℂ → Λ → ℂ} (hcore : ∀ k, CoreAt (walkMatrix c Λ) U η n R ε₂ (q k) (Hn k) (gn k)) :
    ∃ g : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch H (walkMatrix c Λ) t z (g z)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ U, Tendsto (fun k => gn (φ k) z) atTop (𝓝 (g z)) ∧
        Tendsto (fun k => shiftedResolvent (Hn (φ k)) (walkMatrix c Λ) (q (φ k)) z (gn (φ k) z)) atTop
          (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z (g z))) := by
  obtain ⟨g, hg, φ, hφ, hconv⟩ := exists_branch_limit_list hc hdeg hM hR hη hδ hε U hU hq hq01 ht1 hH hHerm
    (fun k z hz => (hcore k z hz).1) (fun k z hz x => (hcore k z hz).2.1 x x)
    (fun k z hz x => ((hcore k z hz).2.2.1 x).1) (fun h0 k z hz => by
      have hm : mscOf z = mscBoundary z.re := by
        simp [mscOf, (hU z hz).1, h0]
      have := (hcore k z hz).2.2.2.2.1
      rwa [hm] at this)
  exact ⟨g, fun z hz => (hg z hz).1, φ, hφ, hconv⟩

lemma mscOf_eq {z : ℂ} {η : ℝ} (hz : z.im = η) :
    mscOf z = if 0 < η then scStieltjes ⟨z.re, η⟩ else mscBoundary z.re := by
  have e : (⟨z.re, η⟩ : ℂ) = z := Complex.ext rfl hz.symm
  simp only [mscOf, hz, e]

/-- The bounds of the evolution pass to limits of times, branches and resolvents. -/
theorem coreAt_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {U : List ℂ} {η δ ε₂ R : ℝ} {n : ℕ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : η = 0 → t < 1)
    {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gn : ℕ → ℂ → Λ → ℂ}
    {g : ℂ → Λ → ℂ} (hbr : ∀ z ∈ U, M4.IsStabilityBranch H (walkMatrix c Λ) t z (g z))
    (hconv : ∀ z ∈ U, Tendsto (fun k => gn k z) atTop (𝓝 (g z)) ∧
      Tendsto (fun k => shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) z (gn k z)) atTop
        (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z (g z))))
    (hcore : ∀ k, CoreAt (walkMatrix c Λ) U η n R ε₂ (q k) (Hn k) (gn k)) :
    CoreAt (walkMatrix c Λ) U η n R ε₂ t H g := by
  intro z hz
  obtain ⟨hzη, hzE, hzlam⟩ := hU z hz
  have hpos : 0 < 1 - t + η := by
    rcases hη.lt_or_eq with h | h
    · linarith
    · linarith [ht h.symm]
  have hlam : 1 / 2 < ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ := by linarith
  obtain ⟨hK, hK'⟩ := continuousAt_walkKernels (Λ := Λ) hc hdeg hη hzE hlam ht0 ht1 ht
  rw [← mscOf_eq hzη] at hK hK'
  exact ⟨hbr z hz, evolutionCore_of_tendsto hq (hconv z hz).2 (hconv z hz).1 hpos hK hK' fun k => (hcore k z hz).2⟩

/-- The further conditions `Q` pass to limits along convergent times, inputs, branches and resolvents, given the bounds of the
evolution along the sequence and at the limit. -/
def LimitClosed (c : Cond) (U : List ℂ) (η : ℝ) (n : ℕ) (R ε₂ sJ sF : ℝ)
    (Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → (ℂ → Λ → ℂ) → Prop) :
    Prop :=
  ∀ (tk : ℕ → ℝ) (t : ℝ) (Hk H₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (gk g₀k : ℕ → ℂ → Λ → ℂ) (g g₀ : ℂ → Λ → ℂ), Tendsto tk atTop (𝓝 t) → Tendsto Hk atTop (𝓝 H) →
    Tendsto H₀k atTop (𝓝 H₀) → sJ ≤ t → t ≤ sF →
    (∀ z ∈ U, Tendsto (fun k => gk k z) atTop (𝓝 (g z)) ∧ Tendsto (fun k => g₀k k z) atTop (𝓝 (g₀ z)) ∧
      Tendsto (fun k => shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) z (gk k z)) atTop
        (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z (g z))) ∧
      Tendsto (fun k => shiftedResolvent (H₀k k) (walkMatrix c Λ) sJ z (g₀k k z)) atTop
        (𝓝 (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z)))) →
    (∀ k, sJ ≤ tk k ∧ tk k ≤ sF) →
    (∀ k, CoreAt (walkMatrix c Λ) U η n R ε₂ (tk k) (Hk k) (gk k)) →
    (∀ k, CoreAt (walkMatrix c Λ) U η n R ε₂ sJ (H₀k k) (g₀k k)) →
    CoreAt (walkMatrix c Λ) U η n R ε₂ t H g → CoreAt (walkMatrix c Λ) U η n R ε₂ sJ H₀ g₀ →
    (∀ k, Q (tk k) (Hk k) (H₀k k) (gk k) (g₀k k)) → Q t H H₀ g g₀

/-- **The set of the common stop is closed**, if the further conditions `Q` pass to limits along convergent times, inputs,
branches and resolvents (and hold at the limit given the branch conditions there). -/
theorem isClosed_region {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {U : List ℂ} {η δ ε₂ R sJ sF : ℝ} {n : ℕ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ) (hε : 2 * ε₂ < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hsJ : 0 ≤ sJ) (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → (ℂ → Λ → ℂ) → Prop}
    (hQ : LimitClosed c U η n R ε₂ sJ sF Q) :
    IsClosed (region (walkMatrix c Λ) U η n R ε₂ sJ sF Q) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨xk, hxk, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose hk1 hk2 hkH hkH₀ gk g₀k hkc hkc₀ hkQ using hxk
  have ht : Tendsto (fun k => (xk k).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hlim
  have hH : Tendsto (fun k => ((xk k).2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) atTop
      (𝓝 (x.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) :=
    (continuous_fst.tendsto x.2).comp ((continuous_snd.tendsto x).comp hlim)
  have hH₀ : Tendsto (fun k => ((xk k).2.2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) atTop
      (𝓝 (x.2.2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) :=
    (continuous_snd.tendsto x.2).comp ((continuous_snd.tendsto x).comp hlim)
  have hx1 : sJ ≤ x.1 := ge_of_tendsto' ht hk1
  have hx2 : x.1 ≤ sF := le_of_tendsto' ht hk2
  have hHerm := QD.Lib.BranchMeasurable.isHermitian_of_tendsto hH hkH
  have hHerm₀ := QD.Lib.BranchMeasurable.isHermitian_of_tendsto hH₀ hkH₀
  have hq01 : ∀ k, 0 ≤ (xk k).1 ∧ (xk k).1 ≤ 1 := fun k => ⟨hsJ.trans (hk1 k), (hk2 k).trans hsF⟩
  -- branches at the time `t` along a subsequence `φ`
  obtain ⟨g, hg, φ, hφ, hconv⟩ := exists_coreAt_limit hc hdeg hM hR hη hδ hε hU ht hq01
    (fun h0 => hx2.trans_lt (hsF1 h0)) hH hHerm hkc
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- branches at `s_J` along a further subsequence `ψ`
  obtain ⟨g₀, hg₀, ψ, hψ, hconv₀⟩ := exists_coreAt_limit (q := fun _ => sJ) hc hdeg hM hR hη hδ hε hU
    tendsto_const_nhds (fun _ => ⟨hsJ, (hk1 0).trans ((hk2 0).trans hsF)⟩)
    (fun h0 => ((hk1 0).trans (hk2 0)).trans_lt (hsF1 h0)) (hH₀.comp hφt) hHerm₀ (fun k => hkc₀ (φ k))
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφt.comp hψt
  have hsJ1 : sJ ≤ 1 := (hk1 0).trans ((hk2 0).trans hsF)
  have hc1 := coreAt_of_tendsto hc hdeg hη hδ hU (ht.comp hφψ) (hsJ.trans hx1) (hx2.trans hsF)
    (fun h0 => hx2.trans_lt (hsF1 h0)) hg (fun z hz => ⟨((hconv z hz).1).comp hψt, ((hconv z hz).2).comp hψt⟩)
    (fun k => hkc (φ (ψ k)))
  have hc2 := coreAt_of_tendsto (q := fun _ => sJ) hc hdeg hη hδ hU tendsto_const_nhds hsJ hsJ1
    (fun h0 => ((hk1 0).trans (hk2 0)).trans_lt (hsF1 h0)) hg₀ (fun z hz => (hconv₀ z hz))
    (fun k => hkc₀ (φ (ψ k)))
  have h3 := hQ (fun k => (xk (φ (ψ k))).1) x.1 (fun k => (xk (φ (ψ k))).2.1)
    (fun k => (xk (φ (ψ k))).2.2) x.2.1 x.2.2 (fun k => gk (φ (ψ k))) (fun k => g₀k (φ (ψ k))) g g₀
    (ht.comp hφψ) (hH.comp hφψ) (hH₀.comp hφψ) hx1 hx2
    (fun z hz => ⟨((hconv z hz).1).comp hψt, (hconv₀ z hz).1, ((hconv z hz).2).comp hψt, (hconv₀ z hz).2⟩)
    (fun k => ⟨hk1 _, hk2 _⟩) (fun k => hkc _) (fun k => hkc₀ _) hc1 hc2 (fun k => hkQ _)
  exact ⟨hx1, hx2, hHerm, hHerm₀, g, g₀, hc1, hc2, h3⟩

/-- Conditions closed under limits may be combined. -/
lemma LimitClosed.and {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ}
    {Q₁ Q₂ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → (ℂ → Λ → ℂ) → Prop}
    (h₁ : LimitClosed c U η n R ε₂ sJ sF Q₁) (h₂ : LimitClosed c U η n R ε₂ sJ sF Q₂) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H H₀ g g₀ => Q₁ t H H₀ g g₀ ∧ Q₂ t H H₀ g g₀ :=
  fun tk t Hk H₀k H H₀ gk g₀k g g₀ ht hH hH₀ h1 h2 hconv hk hc hc₀ hcl hcl₀ hQ =>
    ⟨h₁ tk t Hk H₀k H H₀ gk g₀k g g₀ ht hH hH₀ h1 h2 hconv hk hc hc₀ hcl hcl₀ fun k => (hQ k).1,
      h₂ tk t Hk H₀k H H₀ gk g₀k g g₀ ht hH hH₀ h1 h2 hconv hk hc hc₀ hcl hcl₀ fun k => (hQ k).2⟩

/-- A condition on the input alone that passes to limits. -/
lemma limitClosed_input {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ}
    {P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hP : ∀ (Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) H, Tendsto Hk atTop (𝓝 H) → (∀ k, P (Hk k)) → P H) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun _ H _ _ _ => P H :=
  fun _ _ Hk _ H _ _ _ _ _ _ hH _ _ _ _ _ _ _ _ _ hQ => hP Hk H hH hQ

/-- The off-diagonal bound (8.4) passes to limits. -/
lemma limitClosed_offDiagonal {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF R' : ℝ} :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun _ H _ _ _ => M4.OffDiagonalBound R' H :=
  limitClosed_input fun _ _ hH hk => offDiagonalBound_of_tendsto hH hk

/-- `0 < 1 - t + η` on `[s_J, s_fin]`, with `s_fin ≤ 1` and `s_fin < 1` at `η = 0`. -/
lemma one_sub_add_pos {η sF t : ℝ} (hη : 0 ≤ η) (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) (ht : t ≤ sF) :
    0 < 1 - t + η := by
  rcases hη.lt_or_eq with h | h
  · linarith
  · linarith [hsF1 h.symm]

/-- The basic bounds Definition 8.6 (at any `L`, `R'`) pass to limits. -/
lemma limitClosed_basic {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF L R' : ℝ} (hη : 0 ≤ η) (hsF : sF ≤ 1)
    (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H H₀ g g₀ => ∀ z ∈ U,
      M4.BasicBounds n L R' (heightLength (1 - t) η) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
        (shiftedResolvent H (walkMatrix c Λ) t z (g z)) := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ _ h2 hconv _ _ _ _ _ hQ z hz
  have hh : Tendsto (fun k => heightLength (1 - tk k) η) atTop (𝓝 (heightLength (1 - t) η)) :=
    (continuousAt_heightLength (one_sub_add_pos hη hsF hsF1 h2)).tendsto.comp ht
  exact basicBounds_of_tendsto hh (hconv z hz).2.2.2 (hconv z hz).2.2.1 fun k => hQ k z hz

/-- The moment condition (8.10) passes to limits. -/
lemma limitClosed_moment {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {U : List ℂ} {η δ : ℝ}
    {n : ℕ} {R ε₂ sJ sF : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hsJ : 0 ≤ sJ) (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H _ g _ => ∀ z ∈ U,
      M4.MomentHyp (walkMatrix c Λ) t η (mscOf z) (shiftedResolvent H (walkMatrix c Λ) t z (g z)) := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ h1 h2 hconv _ _ _ _ _ hQ z hz
  obtain ⟨hzη, hzE, hzlam⟩ := hU z hz
  have hlam : 1 / 2 < ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ := by linarith
  obtain ⟨-, hK'⟩ := continuousAt_walkKernels (Λ := Λ) hc hdeg hη hzE hlam (hsJ.trans h1) (h2.trans hsF)
    (fun h0 => h2.trans_lt (hsF1 h0))
  rw [← mscOf_eq hzη] at hK'
  exact momentHyp_of_tendsto ht (hconv z hz).2.2.1 (one_sub_add_pos hη hsF hsF1 h2) hK' fun k => hQ k z hz

end QD.Propagation
