module

public import QD.Proofs.M8Square.GridStr
public import QD.Proofs.M8Square.JumpPath

/-!
# Lemma 13.10, item (1''): the grid of a setting, assembled

`GridData.part`: the `GridPart` of the concrete grid (every field from `GridVal`/`GridStr`). `GridData.ident`: its objects
are the statement's (`GridIdent`), given the three facts linking the events to the reached sides (`GridData.SideFacts`:
the fields `rr`, `run`, `stop` of `GridIdent`). `exists_gridData`: every setting carries a `GridData`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.M8ParamMk QD.Lib.M8SquareShared

variable {d : Det} {Kc : DriftConsts}

namespace GridData

variable {X : Setting d} (g : GridData X Kc) (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc)

/-- **The grid of the setting**, with every hypothesis of `absorb_grid` except the jump bound. -/
noncomputable def part : GridPart X.P' where
  K := gridK d
  jf := d.jfin
  E := g.E
  E' := g.E'
  x := gridX X Kc
  y := g.y
  w := g.w
  z := g.z
  i₀ := gridI0 d
  a := gridA d
  D := gridDr d Kc
  β := gridBe d Kc
  K₀ := (1 + Kc.Cf) * 36 * d.nobs ^ 5
  X0 := (1 + Kc.Cf) * 36 * d.nobs ^ 5
  Dtot := DtotF d Kc
  βtot := βtotF d Kc
  ε := εF d Kc
  n5 := d.nobs ^ 5
  hE'E := fun _ => Set.inter_subset_left
  hnext := g.E_succ_subset
  hx0 := fun j i ω _ => gridX_nonneg X hn j i ω
  hy0 := fun j i ω _ => g.z_nonneg hn j i _ ω
  hz0 := fun j k u ω _ => g.z_nonneg hn j k u ω
  hx := fun j i hi => g.integrable_x hstab hD hn j i hi.le
  hx' := fun j i hi => g.integrable_x' hstab hD hn j i hi
  hy := fun j i hi => g.integrable_y j i hi
  hz := fun j k u hk => g.integrable_z j k u hk
  hw := fun j k u hk => g.integrable_w j k u hk
  hwz := fun j k u ω _ => g.w_le_z hn j k u ω
  hl := fun j i hi => g.integrable_jump hstab hD hn j i hi
  hD := gridDr_nonneg hn
  hβ := gridBe_nonneg hn
  hε := by
    have := hn.hCf
    have : 0 < d.ℓin := by linarith [hn.one_le_ℓin]
    unfold εF
    positivity
  hn5 := by positivity
  hK₀ := by
    have := hn.hCf
    positivity
  hβt := by
    have := beta0_nonneg hn
    have := hn.hCf
    have : 0 ≤ Real.log d.ℓ := Real.log_nonneg (by linarith [hn.one_le_ℓin, hn.hLℓ])
    unfold βtotF
    positivity
  hDs := fun j _ => sum_gridDr_le hD hn j
  hβs := fun _ hj => sum_gridBe_le hn hj
  hκ := hn.hκ
  hbdd := g.bdd hstab hD hn
  hpre := fun _ hj _ hk hki _ hu => g.pre hstab hD hn hj hk hki hu
  hstrB := fun _ hB0 hV _ hj => ⟨fun i hi hiK => g.str_z hn hB0 hV hj hi hiK ⟨gridA_mono (Nat.le_succ i), le_rfl⟩,
    fun _ hk hkK _ hu => g.str_z hn hB0 hV hj hk hkK hu, fun hK => g.start hstab hD hn hj hK⟩

/-- The events are the reached sides on initialized samples (the fields `rr`, `run`, `stop` of `GridIdent`). -/
def SideFacts : Prop :=
  (∀ ω, X.RL ω d.s₀ → ω ∉ g.N₀ → ∀ i ≤ gridK d, (ω ∈ g.E i ↔ X.RR ω (gridA d i))) ∧
  (∀ ω, X.RL ω d.s₀ → ω ∉ g.N₀ → ∀ i < gridK d, ω ∈ g.E' i → ∀ t : ℝ≥0, gridA d i < t → t ≤ g.ρ i ω →
    X.RL ω t) ∧
  (∀ ω, X.RL ω d.s₀ → ω ∉ g.N₀ → ∀ i < gridK d, ω ∈ g.E i → ∀ t : ℝ≥0, gridA d i < t → t ≤ gridA d (i + 1) →
    (ω ∈ g.E' i → g.ρ i ω < t) → ¬ X.RL ω t) ∧
  (∀ ω, X.RL ω d.s₀ → ω ∉ g.N₀ → ∀ i < gridK d, ω ∈ g.E' i →
    gridA d i < g.ρ i ω ∧ (g.ρ i ω < gridA d (i + 1) → ¬ X.RR ω (g.ρ i ω)))

include hstab hD hn in
/-- **The operator bound along a running stretch** (the live conjunct of `stretch_pack` and `boxdata_le_of_good`). -/
lemma live {i : ℕ} (hi : i ≤ d.jfin) {k : ℕ} (hk : k < gridK d) {ω : X.Ω} (hN : ω ∉ g.N₀) (hω : ω ∈ g.E' k)
    {t : ℝ≥0} (h1 : gridA d k ≤ t) (h2 : t ≤ g.ρ k ω) (hh : heightLength (1 - (t : ℝ)) (M8.eta d.ℓ i) ≤ d.nobs) :
    d.val 1 i t (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (gridA d k) t ω) ≤ 36 * d.nobs ^ 5 := by
  have hp := (g.pack hk).2.2.2.1 ω hω (g.not_mem_N hN k) t h1 h2
  have hcard : (d.Λobs.card : ℝ) ≤ d.nobs ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube hD.hΛobs]
    push_cast
    exact le_rfl
  have ht1 : (t : ℝ) < 1 := (NNReal.coe_le_coe.2 (h2.trans ((g.hρ k).1 ω).2)).trans_lt (gridA_lt_one hn (k + 1))
  have := boxdata_le_of_good hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM (gridA_lt_one hn (k + 1)).le (hn.hη i)
    (mem_stretchF.1 hp i hi) hh d.Λobs hcard
  rw [Det.val, stretchVal_eq d.c d.Λobs 1 d.E d.ℓ i (by linarith [hn.hη i]), one_mul]
  unfold selMass selQf
  rw [param_eq_mk]
  exact this

include hn in
lemma corr_grid {t : ℝ} (ht : M8.IsCorrectionTime d.ℓ d.ℓin t) : ∃ i ≤ gridK d, (gridA d i : ℝ) = t := by
  obtain ⟨i, hi, e⟩ := exists_eq_grid (corr_mem_gridSet hn.one_le_ℓin ht)
  exact ⟨i, by unfold gridK; omega, by rw [gridA_coe hn, e]⟩

/-- **The objects of the grid are the statement's**, given the side facts. -/
theorem ident (hS : g.SideFacts) : GridIdent X (g.part hstab hD hn) Kc g.ρ g.N₀ where
  num := hn
  jf := rfl
  mono := gridA_mono
  a0 := by
    change (gridA d 0 : ℝ) = d.s₀
    rw [gridA_coe hn, grid_gridSet_zero hn.one_le_ℓin hn.hs₀F.le]
  aK := by
    change (gridA d (gridK d) : ℝ) = d.sFin
    rw [gridA_coe hn, grid_gridSet_K hn.one_le_ℓin hn.hs₀F.le le_rfl]
  Kdef := rfl
  aT := gridA_coe hn
  i0K := gridI0_le d
  i0 := fun j _ hi => gridI0_le_iff hn j hi
  corr := fun _ ht _ _ => corr_grid hn ht
  K0 := rfl
  X0 := rfl
  ε := rfl
  n5 := rfl
  D := fun _ _ => rfl
  β := fun _ _ => rfl
  Dtot := rfl
  βtot := rfl
  x := fun j hj i ω => by
    change gridX X Kc j i ω = _
    simp only [gridX, hj, ↓reduceIte]
    rfl
  hρ := fun i ω => (g.hρ i).1 ω
  w := fun j hj k u ω => by
    change g.w j k u ω = _
    simp only [w, hj, ↓reduceIte]
    rfl
  z := fun j hj k u ω => by
    change g.z j k u ω = _
    simp only [z, hj, ↓reduceIte]
    rfl
  y := fun _ _ _ => rfl
  hN₀ := g.null_N₀
  ρE := fun i _ hω hN =>
    gridRho_eq_end X hstab hD hn g.hF (fun i => ⟨(g.hρ i).2.1, (g.hρ i).2.2⟩) i hω (g.not_mem_N hN i)
  left := fun j hj i ω hi hω hN => by
    change g.y j i ω = _
    simp only [y, z, hj, ↓reduceIte]
    exact gridVal_end_eq_left X hn hi j
      (gridRho_eq_end X hstab hD hn g.hF (fun i => ⟨(g.hρ i).2.1, (g.hρ i).2.2⟩) i hω (g.not_mem_N hN i))
  rr := hS.1
  run := hS.2.1
  stopL := hS.2.2.1
  stopR := hS.2.2.2
  live := fun _ hi _ hk _ hN hω _ h1 h2 hh => g.live hstab hD hn hi hk hN hω h1 h2 hh

end GridData

/-- **Every setting carries the data of the concrete grid.** -/
theorem exists_gridData (hin : Inputs) (hD : DetHyp d) (hn : NumHyp d Kc) (X : Setting d) :
    Nonempty (GridData X Kc) := by
  obtain ⟨N, W', hF⟩ := exists_gridFam X hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hn.one_le_ℓin hn.hLℓ gridA_mono fun i => (gridA_Icc hn i).1
  obtain ⟨ρ, hρ⟩ := exists_gridRho X ⟨hin.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ hin.2.2.2.2.2.2.2.2.2.2.2.1 hD hn hF
  exact ⟨⟨N, W', ρ, hF, hρ⟩⟩

/-- **`grid_claim` from the side facts** (the fields `rr`, `run`, `stop`; proved in `GridSides.lean`). -/
theorem grid_claim_of_sides (hin : Inputs)
    (hS : ∀ (d : Det) (Kc : DriftConsts), DetHyp d → NumHyp d Kc → ∀ (X : Setting d) (g : GridData X Kc), g.SideFacts) :
    GridClaim FullHyp := by
  intro d hQ X
  obtain ⟨hD, -, Kc, hn⟩ := hQ
  obtain ⟨g⟩ := exists_gridData hin hD hn X
  exact ⟨g.part hin.2.2.2.2.2.2.2.2.2.2.2.1 hD hn, Kc, g.ρ, g.N₀, g.ident hin.2.2.2.2.2.2.2.2.2.2.2.1 hD hn (hS d Kc hD hn X g)⟩

end QD.M8Square
