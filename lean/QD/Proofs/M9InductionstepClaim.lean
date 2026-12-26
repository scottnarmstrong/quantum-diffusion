module

public import QD.Statements.M9.M9InductionstepClaim
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Mixed
public import QD.Statements.M9.M9Realrelative
public import QD.Statements.M9.M9EventClaim
public import QD.Proofs.M9InductionstepClaim.Good
public import QD.Lib.FContinuationShared

/-!
# Claim `M9InductionstepClaim` (proof of Theorem 3.3)

On the event of Section 14.15 (`M9EventClaim`, failure `n^{-D_raw}`), Lemma 14.22 gives (G4), (G6) and
(14.40) outside a further `C' n^{-D₀-5}`; (14.40) fits in `𝖾_j` with `C_𝖾 = 3 max(C, 0)` and gives (G3) at positive
levels; Lemma 14.23 then gives (G5)–(G6) with `C_G` above the constants of these two lemmas. (G1)–(G2) and, at level
zero, (G3) are clauses of the event, with `C_𝖺` the event's constant. The total failure is at most `n^{-D₀}`.

The input Lemma 14.21 is not used: at level zero its conclusions are part of the event (`M9EventClaim`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M9InductionstepClaim

/-- The facts on the structural parameters used by the step: `B ≥ 1`, `0 < γ₃`, `Bγ₃ ≤ 0.1`, `γ₃ ≤ 0.2`. -/
lemma params_facts {p : M9.Params} (hp : p.Admissible) :
    1 ≤ p.B ∧ 0 < p.γ₃ ∧ p.B * p.γ₃ ≤ 0.1 ∧ p.γ₃ ≤ 0.2 := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, hγ20, hBm, -, -⟩ := hp
  have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBm
  have hB : 1 ≤ p.B := by linarith
  have hB0 : 0 < p.B := by linarith
  have hm1 : min p.γ₂ (min (1 / (10 * p.B)) 0.1) ≤ 1 / (10 * p.B) := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : min p.γ₂ (min (1 / (10 * p.B)) 0.1) ≤ 0.1 := (min_le_right _ _).trans (min_le_right _ _)
  have hm0 : 0 < min p.γ₂ (min (1 / (10 * p.B)) 0.1) := lt_min hγ20 (lt_min (by positivity) (by norm_num))
  have hBm1 : p.B * (1 / (10 * p.B)) = 1 / 10 := by field_simp
  refine ⟨hB, ?_, ?_, ?_⟩ <;> unfold M9.Params.γ₃
  · positivity
  · nlinarith
  · linarith

theorem proof : QD.M9Base.Stmt → QD.M9Mixed.Stmt → QD.M9Realrelative.Stmt → QD.M9EventClaim.Stmt →
    QD.M9InductionstepClaim.Stmt := by
  intro _ hmix hrr hev a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr1, Cb1, hm⟩ := hmix a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr2, Cb2, hr⟩ := hrr a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr3, Cb3, he⟩ := hev a b ha hab hb cstar hc0 hc1
  refine ⟨max Cpr1 (max Cpr2 Cpr3), max Cb1 (max Cb2 Cb3), fun Cpr Cbulk hCpr hCb => ?_⟩
  obtain ⟨hCpr1, hCpr23⟩ := max_le_iff.1 hCpr
  obtain ⟨hCpr2, hCpr3⟩ := max_le_iff.1 hCpr23
  obtain ⟨hCb1, hCb23⟩ := max_le_iff.1 hCb
  obtain ⟨hCb2, hCb3⟩ := max_le_iff.1 hCb23
  obtain ⟨ν1, γ1, hν1, hγ1, E1, q1, m1, hm⟩ := hm Cpr Cbulk hCpr1 hCb1
  obtain ⟨ν2, γ2, hν2, hγ2, E2, q2, m2, hr⟩ := hr Cpr Cbulk hCpr2 hCb2
  obtain ⟨ν3, γ3, hν3, hγ3, E3, q3, m3, he⟩ := he Cpr Cbulk hCpr3 hCb3
  refine ⟨min ν1 (min ν2 ν3), min γ1 (min γ2 γ3), lt_min hν1 (lt_min hν2 hν3), lt_min hγ1 (lt_min hγ2 hγ3),
    fun x y z => max (E1 x y z) (max (E2 x y z) (E3 x y z)), fun x => max (q1 x) (max (q2 x) (q3 x)),
    fun x => max (m1 x) (max (m2 x) (m3 x)), ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hq hqm hmm
  obtain ⟨hν1', hν23⟩ := le_min_iff.1 hν
  obtain ⟨hν2', hν3'⟩ := le_min_iff.1 hν23
  obtain ⟨hγ1', hγ23⟩ := le_min_iff.1 hγ
  obtain ⟨hγ2', hγ3'⟩ := le_min_iff.1 hγ23
  obtain ⟨hE1, hE23⟩ := max_le_iff.1 hCemp
  obtain ⟨hE2, hE3⟩ := max_le_iff.1 hE23
  obtain ⟨hq1, hq23⟩ := max_le_iff.1 hq
  obtain ⟨hq2, hq3⟩ := max_le_iff.1 hq23
  obtain ⟨hm1, hm23⟩ := max_le_iff.1 hmm
  obtain ⟨hm2, hm3⟩ := max_le_iff.1 hm23
  obtain ⟨Nm, hm⟩ := hm p hp hk1 hk2 hk3 hk4 hν1' hγ1' Cemp hE1 hq1 hqm hm1
  obtain ⟨Nr, hr⟩ := hr p hp hk1 hk2 hk3 hk4 hν2' hγ2' Cemp hE2 hq2 hqm hm2
  obtain ⟨Ne, he⟩ := he p hp hk1 hk2 hk3 hk4 hν3' hγ3' Cemp hE3 hq3 hqm hm3
  obtain ⟨hB1, hγ0, hBγ, hγ02⟩ := params_facts hp
  obtain ⟨Cevr, hr⟩ := hr (max Nm (max Nr Ne)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Ceve, he⟩ := he (max Nm (max Nr Ne)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Crr, εr, hεr, hr⟩ := hr (max Cevr Ceve) (le_max_left _ _)
  have he := he (max Cevr Ceve) (le_max_right _ _)
  obtain ⟨Cmix, εm, hεm, hm⟩ := hm (max Nm (max Nr Ne)) (le_max_left _ _) (max Cevr Ceve) Crr
  have hε : 0 < min εr εm := lt_min hεr hεm
  have hr := hr (min εr εm) hε (min_le_left _ _)
  have hm := hm (min εr εm) hε (min_le_right _ _)
  refine ⟨max Cmix Crr, fun CG hCG => ?_⟩
  have hm := hm CG ((le_max_left _ _).trans hCG)
  have hCrr : Crr ≤ CG := (le_max_right _ _).trans hCG
  obtain ⟨Dr, hr⟩ := hr CG
  obtain ⟨De, he⟩ := he CG
  refine ⟨max Dr De, fun D₀ hD₀ => ?_⟩
  have hr := hr D₀ ((le_max_left _ _).trans hD₀)
  obtain ⟨Draw₀, he⟩ := he D₀ ((le_max_right _ _).trans hD₀)
  have he := he (max Draw₀ (D₀ + 1)) (le_max_left _ _)
  have hCe0 : 0 ≤ 3 * max Crr 0 := mul_nonneg (by norm_num) (le_max_right _ _)
  obtain ⟨C', Mr, hr⟩ := hr (max Cevr Ceve) (3 * max Crr 0)
  obtain ⟨Me, he⟩ := he (max Cevr Ceve) (3 * max Crr 0) hCe0 (min εr εm) hε
  obtain ⟨Mm, hm⟩ := hm (max Cevr Ceve) (3 * max Crr 0)
  obtain ⟨Mn, hMn⟩ := exists_le_exp (1 + max C' 0)
  refine ⟨max Cevr Ceve, 3 * max Crr 0, max (max Mr Me) (max Mm Mn),
    fun M hM c hc hdeg Ω mΩ P ℱ W hW j hIH Λ n E 𝒢 Z hdat => ?_⟩
  obtain ⟨hMrMe, hMmMn⟩ := max_le_iff.1 hM
  have hJ0 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ lengthJ M p.B j := QD.Lib.BulkInterval.lengthJ_zero_le hB1 j
  have hJ1 : 1 ≤ lengthJ M p.B j := (QD.Lib.BoundaryLevels.lengthJ_mono hB1).2 j
  have hJn : lengthJ M p.B j ≤ n := by
    refine (Real.self_le_rpow_of_one_le hJ1 (by unfold Numbers.minSideExp; norm_num)).trans hdat.2.1
  have hn : 1 + max C' 0 ≤ (n : ℝ) := ((hMn M (le_max_right _ _ |>.trans hMmMn)).trans hJ0).trans hJn
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) ≤ n := le_trans (by linarith [le_max_right C' 0]) hn
    exact_mod_cast h
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hdat.1 hn1
  have he := he M ((le_max_right _ _).trans hMrMe) c hc hdeg Ω mΩ P ℱ W hW j hIH Λ n E 𝒢 Z hdat
  have hr := hr M ((le_max_left _ _).trans hMrMe) c hc hdeg Ω mΩ P ℱ W hW j hIH Λ n E 𝒢 Z hdat
  have hm := hm M ((le_max_left _ _).trans hMmMn) c hc hdeg j Λ n E 𝒢 Z hdat
  dsimp only at he hr hm
  refine (measure_bad_le P _ _ _ _ _ he hr fun ω hE hC => ?_).trans (ofReal_add_le hn (le_max_right _ _))
  refine good_of_event hE.1 (aj_le M hB1 le_rfl j) fun g hH hR hg hcl gZ hgZ hex => ?_
  obtain ⟨h4, hstep, hcent⟩ := hC g hg
  have h3 := g3_le (M := M) hB1 hγ0.le hBγ hγ02 le_rfl j (fun h0 => by
      subst h0
      simp only [↓reduceIte] at hcl
      exact hcl.2) hstep
  refine ⟨h3, h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCrr
    (Real.rpow_nonneg (by linarith) _))), hm _ g gZ hH hR hg hcl hgZ hex (hcent gZ hgZ) h3⟩

end QD.M9InductionstepClaim
