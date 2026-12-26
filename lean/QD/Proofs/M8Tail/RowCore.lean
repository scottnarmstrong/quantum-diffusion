module

public import QD.Proofs.M8Tail.RowGoodSample
public import QD.Proofs.M8Tail.RowRates
public import QD.Proofs.M8Tail.RowEvent
public import QD.Proofs.M8Tail.RowReached
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.BranchRegularity.PathRight
public import QD.Lib.SiteFacts

/-!
# The bound of (13.24) at fixed constants (proof of Lemma 13.9), plan item (P4)

`row_core`: in the setting of `RowBound` after all constants are fixed (the inputs `live_rates`/`xjump_row` already
instantiated as `hlr`/`hjumpω`, the liveness of the stretch states on a reached sample as `hreachlive`, the numerics as
hypotheses): cut `[s₁, s']` at the corrections inside (`exists_cuts`), run `all_stretches` on the live sets of the stretches,
bound the martingale event by `row_event`, and show that the bad event lies in that event up to the null set where a clause of
`StretchConcl` fails or `Ŵ` is not continuous (`row_good`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8Tail

/-- **The bound of (13.24) at fixed constants.** -/
theorem row_core (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] (hΛ : IsCubeOfSide Λ n) {cd : Cond} (hcl : ∀ x j, cstar ≤ cd x j)
    (hcd : ∀ x, cd.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    {z : ℂ} {η : ℝ} (hzη : z.im = η) (hz : z.re ∈ Set.Icc a b) (hz0 : 0 < z.im) (hz1 : z.im ≤ 1) {μ B : ℝ}
    (hB : 2 ≤ B) {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ' : Filtration ℝ≥0 mΩ}
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P' ℱ' What)
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hYm : ∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ)))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    {Reach Badd : Ω → Prop} {g₀ : Ω → Λ → ℂ}
    (hg₀ : ∀ ω, Reach ω → IsUpperSolution (hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω)
      (walkMatrix cd Λ) (M8.startTime ℓin) z (g₀ ω))
    {s₁ s' : ℝ} (hs₀0 : 0 ≤ M8.startTime ℓin) (hs₀ : M8.startTime ℓin ≤ s₁) (hss : s₁ < s') (hs' : s' < 1)
    (hreachlive : ∀ ω, Continuous (fun s : ℝ => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) → Reach ω →
      ∀ a' b' : ℝ, M8.startTime ℓin ≤ a' → a' < b' → b' ≤ s' → (∀ x, M8.IsCorrectionTime ℓ ℓin x → a' < x → b' ≤ x) →
      ∀ r ∈ Set.Icc a' b', (r, M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
          (Ytilde ω) a' + (hermitianBM (walkMatrix cd Λ) What r.toNNReal ω -
            hermitianBM (walkMatrix cd Λ) What a'.toNNReal ω),
          hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω) ∈
        liveSet (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ)))
          (ℓin ^ (-0.01 : ℝ)) B a' b')
    {C : ℝ} (hC : 0 < C)
    (hlr : ∀ t₀ t₁ : ℝ, M8.startTime ℓin ≤ t₀ → t₁ ≤ s' →
      ∀ Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Hr.IsHermitian → ∀ gr : Λ → ℂ,
        IsUpperSolution Hr (walkMatrix cd Λ) (M8.startTime ℓin) z gr → ∀ op : Bool,
      ∀ p ∈ liveSet (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ)))
          (ℓin ^ (-0.01 : ℝ)) B t₀ t₁,
        p.2.1.IsHermitian → p.2.2 = Hr → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
          G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
          G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
        (∀ (v : Λ → ℂ) (Ku : ℝ), 0 < Ku → (∀ x, ‖v x‖ ≤ Ku) → ∀ x : Λ,
          ∑ ι, ‖(opM op (pairNoise (walkMatrix cd Λ) p.1 G₁ G₂ ι) *ᵥ v) x‖ ^ 2 ≤
              C * M8.radius ℓin ^ 12 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 6 * Ku ^ 2 ∧
            ‖(opM op (M3.residualDrift (walkMatrix cd Λ) p.1 G₁ G₂ Finset.univ) *ᵥ v) x‖ ≤
              C * M8.radius ℓin ^ 1000 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 4 * Ku) ∧
        ∀ y, ∑ x, ‖(opM op (twoRes G₁ G₂) * cplx (walkMatrix cd Λ)) y x‖ * (gr x).im ≤
          2 / (1 - p.1) * (gr y).im)
    {side : Bool}
    (hjumpω : ∀ ω, Reach ω → Badd ω → ∀ t, M8.IsCorrectionTime ℓ ℓin t → s₁ < t → t ≤ s' → (t < s' ∨ side = true) →
      ∀ gl gr : Λ → ℂ,
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
        (Ytilde ω) t) (walkMatrix cd Λ) t z gl →
      IsUpperSolution (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
        (Ytilde ω) t) (walkMatrix cd Λ) t z gr →
      normInfInf (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What
            s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z gr)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
            (Ytilde ω) t) (walkMatrix cd Λ) t z gr)ᴴ -
        twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What
            s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z gl)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
            (Ytilde ω) t) (walkMatrix cd Λ) t z gl)ᴴ) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - s') η ^ 2 ∧
      normOneOne (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What
            s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z gr)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
            (Ytilde ω) t) (walkMatrix cd Λ) t z gr)ᴴ -
        twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What
            s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z gl)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
            (Ytilde ω) t) (walkMatrix cd Λ) t z gl)ᴴ) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - s') η ^ 2)
    {Kc K : ℝ} (hNc : (M8.correctionsFrom ℓ ℓin s₁ : ℝ) + 1 ≤ Kc)
    (hkL : 4 * Kc * (2 * C + 4) ≤ ℓin ^ (0.003 : ℝ)) (h8C : 8 * C ≤ ℓin ^ (9 / 10000 : ℝ))
    (hfin : 4 * Kc * (n : ℝ) ^ 3 * Real.exp (-(ℓin ^ (1 / 1000 : ℝ))) ≤ ℓin ^ (-K))
    (hR6 : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 6)
    (hQ1 : 1 ≤ (1 - s₁) / (1 - s')) (hQ : (1 - s₁) / (1 - s') ≤ ℓin ^ (1 / 10 ^ 7 : ℝ))
    (hδh : (s' - s₁) * heightLength (1 - s') η ^ 2 ≤ (1 - s₁) / (1 - s'))
    (f : Λ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (tr : Bool) :
    P' {ω | (Reach ω ∧ Badd ω) ∧ ∃ g₁ g : Λ → ℂ,
        IsUpperSolution (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
          (Ytilde ω) s₁) (walkMatrix cd Λ) s₁ z g₁ ∧
        IsUpperSolution (if side = true then M8.comparisonPath ℓ ℓin
            (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s'
          else M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s')
          (walkMatrix cd Λ) s' z g ∧
        ∃ x : Λ, ℓin ^ (-0.015 : ℝ) * heightLength (1 - s') η ^ 2 <
          ‖(opM tr (twoRes (shiftedResolvent (if side = true then M8.comparisonPath ℓ ℓin
              (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s'
            else M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s')
              (walkMatrix cd Λ) s' z g) (shiftedResolvent (if side = true then M8.comparisonPath ℓ ℓin
              (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s'
            else M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s')
              (walkMatrix cd Λ) s' z g)ᴴ -
            continuation (walkMatrix cd Λ) (s' - s₁) (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin
              (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) s₁) (walkMatrix cd Λ) s₁ z g₁)
              (shiftedResolvent (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
                (Ytilde ω) s₁) (walkMatrix cd Λ) s₁ z g₁)ᴴ)) *ᵥ f) x‖} ≤
      ENNReal.ofReal (ℓin ^ (-K)) := by
  classical
  have hR : 0 < M8.radius ℓin := Real.rpow_pos_of_pos (by linarith) _
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  have hM0 : 0 < M := hM
  have hs₀1 : M8.startTime ℓin ≤ 1 := by linarith
  -- the cuts
  obtain ⟨k, c', hk, hcs0', hck', hcm, hgap', hmem⟩ := exists_cuts hss
    ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (fun x => s₁ < x ∧ x < s'))
    (fun x hx => (Finset.mem_filter.1 hx).2)
  have hbd : ∀ i ≤ k, s₁ ≤ c' i ∧ c' i ≤ s' := by
    have := chain_bounds (fun i hi => (hcm i hi).le)
    intro i hi
    rw [← hcs0', ← hck']
    exact this i hi
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ≥0, ∀ i, c i = (c' i).toNNReal := ⟨_, fun _ => rfl⟩
  have hcc : ∀ i ≤ k, (c i : ℝ) = c' i := fun i hi => by
    rw [hcdef, Real.coe_toNNReal _ (by linarith [(hbd i hi).1])]
  have hcs0 : (c 0 : ℝ) = s₁ := by rw [hcc 0 (Nat.zero_le _), hcs0']
  have hck : (c k : ℝ) = s' := by rw [hcc k le_rfl, hck']
  have hclt : ∀ i < k, c i < c (i + 1) := fun i hi => by
    rw [← NNReal.coe_lt_coe, hcc i hi.le, hcc (i + 1) hi]
    exact hcm i hi
  have hcle : ∀ i < k, c i ≤ c (i + 1) := fun i hi => (hclt i hi).le
  have hcb : ∀ i ≤ k, s₁ ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ s' := fun i hi => by
    rw [hcc i hi]
    exact hbd i hi
  have hgap : ∀ i < k, ∀ x, M8.IsCorrectionTime ℓ ℓin x → ¬ ((c i : ℝ) < x ∧ x < c (i + 1)) := by
    intro i hi x hx hcx
    rw [hcc i hi.le, hcc (i + 1) hi] at hcx
    refine hgap' i hi x (Finset.mem_filter.2 ⟨(QD.Lib.M8Path.finite_correctionTimes hL).mem_toFinset.2 hx, ?_, ?_⟩) hcx
    · linarith [(hbd i hi.le).1, hcx.1]
    · linarith [(hbd (i + 1) hi).2, hcx.2]
  have hcorr : ∀ i, 0 < i → i < k → M8.IsCorrectionTime ℓ ℓin (c i) := fun i h1 h2 => by
    rw [hcc i h2.le]
    exact (QD.Lib.M8Path.finite_correctionTimes hL).mem_toFinset.1 (Finset.mem_filter.1 (hmem i h1 h2)).1
  have hkK : (k : ℝ) ≤ Kc := by
    have h1 := cuts_card_le hcm hmem
    have h2 : (((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter
        (fun x => s₁ < x ∧ x < s')).card : ℝ) ≤ M8.correctionsFrom ℓ ℓin s₁ := by
      norm_cast
      rw [M8.correctionsFrom, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun x hx => ?_) ((QD.Lib.M8Path.finite_correctionTimes hL).subset fun x hx => hx.1)
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hx
      exact ⟨(QD.Lib.M8Path.finite_correctionTimes hL).mem_toFinset.1 h1, h2.le⟩
    have h3 : (k : ℝ) ≤ (((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter
        (fun x => s₁ < x ∧ x < s')).card : ℝ) + 1 := by exact_mod_cast h1
    linarith
  -- the inputs of the stretches
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ i ω, Hc i ω =
      M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) (c i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Hr, hHr⟩ : ∃ Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ ω, Hr ω =
      hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω := ⟨_, fun _ => rfl⟩
  have hHcm : ∀ i < k, Measurable[ℱ' (c i)] (Hc i) := by
    intro i _
    have h1 := QD.Lib.M8Stretch.measurable_corrConst ℱ' hL hLℓ
      (Hh := fun ω s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) hYm (c i)
    have h2 := QD.Lib.M8Stretch.measurable_hermitianBM (walkMatrix cd Λ) (t := c i) (fun ι => hW.2.2.2.1 ι (c i))
    have e : Hc i = fun ω => (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
        (Ytilde ω) (c i) - hermitianBM (walkMatrix cd Λ) What ((c i : ℝ)).toNNReal ω) +
          hermitianBM (walkMatrix cd Λ) What (c i) ω := by
      funext ω
      rw [hHc, Real.toNNReal_coe, sub_add_cancel]
    rw [e]
    exact h1.add h2
  have hHrm : Measurable[ℱ' (c 0)] Hr := by
    have e : Hr = fun ω => hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω := funext hHr
    rw [e]
    refine (QD.Lib.M8Stretch.measurable_hermitianBM _ (fun ι => hW.2.2.2.1 ι _)).mono (ℱ'.mono ?_) le_rfl
    rw [← NNReal.coe_le_coe, hcs0, Real.coe_toNNReal _ hs₀0]
    exact hs₀
  have hHH : ∀ ω u, (hermitianBM (walkMatrix cd Λ) What u ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ u ω
  have hHerm : ∀ i < k, ∀ ω, (Hc i ω).IsHermitian := fun i _ ω => by
    rw [hHc]
    exact QD.Lib.M8Stretch.isHermitian_comparisonPath hL (fun u => hHH ω _) (hYH ω) _
  have hHrH : ∀ ω, (Hr ω).IsHermitian := fun ω => by
    rw [hHr]
    exact hHH ω _
  have hFc : ∀ i < k, IsClosed (liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1))) := fun i hi =>
    isClosed_liveSet _ _ _ _ _ _ _ _ _ _ _ (by linarith [(hcb (i + 1) hi).2]) hB
  have hbr : ∀ i < k, ∀ p ∈ liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1)), ∃ g, BranchAt (walkMatrix cd Λ) z p g := by
    intro i _ p hp
    obtain ⟨g, G, J, K', gr, Gr, hl⟩ := hp.2
    obtain ⟨hG, -, -, -, hup, -, hunit⟩ := hl.spec hz0
    subst hG
    exact ⟨g, hup, hunit⟩
  have hFup : ∀ i < k, ∀ p ∈ liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1)), ∃ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g :=
    fun i _ p hp => exists_upper_of_live hz0 hp
  obtain ⟨G₁f, G₂f, τ, G₁, G₂, Nd, ⟨τf, Ndf, hSf⟩, hS⟩ := all_stretches hIto hFormula hExists hRC hc0 hc1 ha hab hb
    hΛ cd hcl hcd hM hz hz0 hz1 hW hk hcle (by rw [hck]; exact hs'.le) hHcm hHrm hHerm
    (F := fun i => liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1))) hFc hbr f s' tr
  -- the martingale event
  have hh : 0 < heightLength (1 - s') η := Real.rpow_pos_of_pos (by rw [← hzη]; linarith) _
  have hKu : 0 < 1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s')) := by
    have := hQ1
    positivity
  have hυ : 0 < ℓin ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have him0 : ∀ p ∈ liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c 0) (c (0 + 1)), p.2.1.IsHermitian → ∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
      ∀ x, (M8.radius ℓin ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ M8.radius ℓin ^ 2 := fun p hp hH g hg x => by
    have ht := time_of_live hp
    exact live_im_bounds hM0 hcf hcd hz0 hp hH (by linarith [ht.1, (hcb 0 hk.le).1])
      (by linarith [ht.2, (hcb 1 hk).2]) hg x
  have hgdb := gd_bound hM0 hcf hcd hz0 (P := P') (ℱ := ℱ') hf (by rw [hcs0]; exact hss.le) hs' hSf (hHerm 0 hk)
    (hFup 0 hk) hR him0
  have hEv := row_event hRC hFormula hVille hW hHerm hS
    (ρ := C * M8.radius ℓin ^ 12 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 6 *
      (1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s'))) ^ 2)
    (K := C * M8.radius ℓin ^ 12 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 4 *
      (1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s'))) ^ 2 * ((1 - s₁) / (1 - s')))
    (u := ℓin ^ (-0.019 : ℝ) * heightLength (1 - s') η ^ 2) (Ku := 1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s')))
    (by have := hQ1; positivity) (by positivity) (fun i hi => by
      have hΔ : ((c (i + 1) : ℝ) - c i) * heightLength (1 - s') η ^ 2 ≤ (1 - s₁) / (1 - s') :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith [(hcb i hi.le).1, (hcb (i + 1) hi).2]) (sq_nonneg _)) hδh
      have hA0 : 0 ≤ C * M8.radius ℓin ^ 12 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 4 *
          (1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s'))) ^ 2 := by positivity
      calc _ = (C * M8.radius ℓin ^ 12 * ℓin ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') η ^ 4 *
            (1 + M8.radius ℓin ^ 4 * ((1 - s₁) / (1 - s'))) ^ 2) *
            (((c (i + 1) : ℝ) - c i) * heightLength (1 - s') η ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hΔ hA0) (by positivity)
    (fun i hi => by
      filter_upwards [hgdb] with ω hω _ s hs1 hs2 x
      have := hω s (le_trans (NNReal.coe_le_coe.2 ((chain_bounds hcle) i hi.le).1) (NNReal.coe_le_coe.2 hs1))
        (le_trans (NNReal.coe_le_coe.2 hs2) (hcb (i + 1) hi).2) x
      exact this.trans_eq (by rw [hcs0])) hHrH
    (fun i hi p hp hH1 hH2 G₁' G₂' hcl' v hv x => by
      obtain ⟨g, G, J, K', gr, Gr, hl⟩ := hp.2
      exact ((hlr (c i) (c (i + 1)) (hs₀.trans (hcb i hi.le).1) (hcb (i + 1) hi).2 p.2.2 hH2 gr
        (hl.spec hz0).2.2.2.2.2.1 tr p hp hH1 rfl G₁' G₂' hcl').1 v _ hKu hv x).1)
  have hEv' := hEv.trans (ENNReal.ofReal_le_ofReal (le_trans (num_union hL hC hh hQ1 hQ h8C (Nat.cast_nonneg k)
    (Nat.cast_nonneg (Fintype.card Λ))) (le_trans ?_ hfin)))
  swap
  · rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    push_cast
    have := Real.exp_pos (-(ℓin ^ (1 / 1000 : ℝ)))
    have : 0 ≤ (n : ℝ) ^ 3 := by positivity
    gcongr
  -- the bad event lies in the martingale event up to a null set
  have hae2 := (Set.finite_lt_nat k).eventually_all.2 fun i hi => (hS i hi).ae
  have hae3 : ∀ᵐ ω ∂P', ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  refine (measure_mono_ae (((hSf.ae.and hae2).and hae3).mono fun ω hω hbad => ?_)).trans hEv'
  obtain ⟨⟨hRe, hBa⟩, g₁, g, hg₁, hg, x, hx⟩ := hbad
  by_contra hE
  have hcont : Continuous (fun s : ℝ => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) :=
    (QD.Lib.BranchRegularity.continuous_hermitianBM hω.2).comp continuous_real_toNNReal
  have hlive : ∀ i < k, ∀ r, c i ≤ r → r ≤ c (i + 1) →
      stretchState (walkMatrix cd Λ) What (c i) (Hc i) Hr r ω ∈ liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1)) := by
    intro i hi r h1 h2
    have := hreachlive ω hcont hRe (c i) (c (i + 1)) (hs₀.trans (hcb i hi.le).1) (NNReal.coe_lt_coe.2 (hclt i hi))
      (hcb (i + 1) hi).2 (fun x hx h => not_lt.1 fun h' => hgap i hi x hx ⟨h, h'⟩) r
      ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩
    convert this using 1
    simp only [stretchState, hHc, hHr, Real.toNNReal_coe]
  have hp0 := hlive 0 hk (c 0) le_rfl (hcle 0 hk)
  have hg0' : IsUpperSolution (Hr ω) (walkMatrix cd Λ) (M8.startTime ℓin) z (g₀ ω) := by
    rw [hHr]
    exact hg₀ ω hRe
  have hg₁b : ∀ g₁', IsUpperSolution (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
      (Ytilde ω) s₁) (walkMatrix cd Λ) s₁ z g₁' →
      ∀ x, (M8.radius ℓin ^ 2)⁻¹ ≤ (g₁' x).im ∧ (g₁' x).im ≤ M8.radius ℓin ^ 2 := by
    intro g₁' hg' x'
    refine him0 _ hp0 (isHermitian_stretchState (hHerm 0 hk ω)) g₁' ?_ x'
    change IsUpperSolution (Hc 0 ω + (hermitianBM (walkMatrix cd Λ) What (c 0) ω -
      hermitianBM (walkMatrix cd Λ) What (c 0) ω)) (walkMatrix cd Λ) ((c 0 : ℝ≥0) : ℝ) z g₁'
    rw [sub_self, add_zero, hHc, hcs0]
    exact hg'
  refine absurd (row_good hM0 hcf hcd hL hz0 (P := P') (ℱ := ℱ') (W := What) (ω := ω)
    (Hh := fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Yt := Ytilde ω)
    (fun t => by simp only [Real.toNNReal_coe]) hk hcs0 hck hclt (by linarith) hs' hgap hcorr
    (fun i _ => hHc i ω) (fun i hi => hHerm i hi ω) (F := fun i => liveSet (M := M) (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ
      (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B (c i) (c (i + 1))) hFup hlive hf
    hSf hω.1.1 (fun hA => firstDir_of_mem hA) hS (fun i hi => hω.1.2 i hi) (h := heightLength (1 - s') η)
    (C := C) rfl hE hg₁b
    (fun i hi p hp hH hr G₁' G₂' hcl' v hv x' => ((hlr (c i) (c (i + 1)) (hs₀.trans (hcb i hi.le).1)
      (hcb (i + 1) hi).2 (Hr ω) (hHrH ω) (g₀ ω) hg0' tr p hp hH hr G₁' G₂' hcl').1 v _ hKu hv x').2)
    (w := fun y => (g₀ ω y).im) (fun y => live_ref_weight hM0 hcf hcd hz0 hR hR6 hp0 (hHrH ω) hs₀0 hs₀1 hg0' y)
    (fun i hi p hp hH hr G₁' G₂' hcl' y => (hlr (c i) (c (i + 1)) (hs₀.trans (hcb i hi.le).1)
      (hcb (i + 1) hi).2 (Hr ω) (hHrH ω) (g₀ ω) hg0' tr p hp hH hr G₁' G₂' hcl').2 y)
    (side := side) (fun h => ite_eq_left h) (fun h => by simp [h]) (hjumpω ω hRe hBa)
    hC.le hh hQ1 hQ hδh (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hkL) hg₁ hg x)
    (not_le.2 hx)

end QD.M8Tail
