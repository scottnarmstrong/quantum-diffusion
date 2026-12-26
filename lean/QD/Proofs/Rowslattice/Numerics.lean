module

public import QD.Proofs.Rowslattice.Glue
public import QD.Defs.M13.Level
public import QD.Lib.BulkInterval
public import QD.Lib.RpowCombine

/-!
# Proposition 18.2: the numerics of piece (b)

Source: ("the total error is at most `J^{-ν₂/10}`"). With `ε = J^{-ν₂/10}/2` (the mesh bound of
`goodSet`) and `J^{200} ≤ r`, every other term of `numErr` is at most a constant (depending on `M`) times `J^{-3ν₂/20}`:
the powers of `r` are at most `J^{-200}` each, `J^{-c} ≤ J^{-min(c, 1200)}` with `10ν₂ ≤ c` (`ν₂ < c_D/10`, `c_D ≤ c`), and
`12ν₁ ≤ 0.06ν₂` (`20ν₁ < ν₂/10`). So `numErr ≤ J^{-ν₂/10}` once `J^{ν₂/20} ≥ 2 numConst`.
-/

@[expose] public section

open scoped Matrix ContDiff

namespace QD.Rowslattice

open QD.Lib.RpowCombine

/-- The constant of the numerics. -/
noncomputable def numConst (M : ℕ) (Cδ CK Cl Ka m : ℝ) : ℝ :=
  4000 * (M : ℝ) ^ 2 + |CK| * (2 + 10 * |Cl| + 2 * Ka * (2 / √m + 8 * |Cl|)) * (3 + |Cδ|) + |CK| * M + |CK| * |Cδ|

/-- The term of the Lipschitz interpolation in the pair (`T1`). -/
lemma numErr_t1_le {M : ℕ} {r J ν₁ g : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν : ν₁ ≤ 200)
    (hg : g ≤ 1200) :
    (r ^ 2)⁻¹ * (M * (((siteBall (r * J ^ ν₁)).card * M : ℝ) *
      (J ^ ν₁ * ((4 * (r ^ 20)⁻¹) * (((r ^ 2)⁻¹ * J ^ (-ν₁) / 2)⁻¹ ^ 3))))) ≤ 4000 * (M : ℝ) ^ 2 * J ^ (-g) := by
  have hJ0 : 0 < J := by linarith
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ (by norm_num)).trans hr
  have hr0 : 0 < r := by linarith
  set u := J ^ ν₁ with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hJ0 _
  have hur : u ≤ r := (Real.rpow_le_rpow_of_exponent_le hJ hν).trans hr
  have hJneg : J ^ (-ν₁) = u⁻¹ := Real.rpow_neg hJ0.le _
  set w : ℝ := ((siteBall (r * u)).card : ℝ) with hw
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hW : w ≤ 125 * r ^ 6 := by
    refine (card_siteBall_le _).trans ?_
    have hR : 0 ≤ r * u := by positivity
    have hc0 : (0 : ℝ) ≤ (⌈r * u⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg hR
    have hc1 : (⌈r * u⌉ : ℝ) < r * u + 1 := Int.ceil_lt_add_one _
    have hru : r * u ≤ r ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hur hr0.le
    rw [abs_of_nonneg hc0, show (125 : ℝ) * r ^ 6 = (5 * r ^ 2) ^ 3 by ring]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith
  have e : (r ^ 2)⁻¹ * (M * ((w * M : ℝ) * (u * ((4 * (r ^ 20)⁻¹) * (((r ^ 2)⁻¹ * u⁻¹ / 2)⁻¹ ^ 3))))) =
      32 * (M : ℝ) ^ 2 * w * u ^ 4 * (r ^ 16)⁻¹ := by
    field_simp
    ring
  rw [hJneg, e]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  calc 32 * (M : ℝ) ^ 2 * w * u ^ 4 * (r ^ 16)⁻¹ ≤ 32 * (M : ℝ) ^ 2 * (125 * r ^ 6) * r ^ 4 * (r ^ 16)⁻¹ := by
        gcongr
    _ = 4000 * (M : ℝ) ^ 2 * (r ^ 6)⁻¹ := by field_simp; ring
    _ ≤ 4000 * (M : ℝ) ^ 2 * J ^ (-g) := by
        gcongr
        refine (inv_pow_le_rpow hJ hr 6).trans (Real.rpow_le_rpow_of_exponent_le hJ ?_)
        push_cast
        linarith

/-- The coefficient term (`T2`): the (17.6), (17.7) and Step 3 errors times the boundary block bound. -/
lemma numErr_t2_le {r J ν₁ ν₂ δ Cδ CK Cl c Ka m : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r)
    (hν₂ : 0 < ν₂) (h12 : 200 * ν₁ ≤ ν₂) (hν₂s : ν₂ ≤ 1 / 1000) (hc : 10 * ν₂ ≤ c) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ Cδ * J ^ (-(1 / 4 : ℝ))) (hKa : 0 ≤ Ka) (hm : 0 < m) :
    (|CK| * J ^ (6 * (2 * ν₁)) * (r ^ 2 * (2 * (r ^ 20)⁻¹)) +
      |CK| * J ^ (6 * (2 * ν₁)) * (|Cl| * J ^ (-c) + |Cl| * J ^ (-c) +
        (2 / (1 / 2) * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹)) +
          2 * Ka * ((r ^ 10)⁻¹ / √m / (1 / 2) +
            |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹) / (1 / 2) ^ 2)))) *
      (3 * J ^ (ν₂ / 20) + δ) ≤
      |CK| * (2 + 10 * |Cl| + 2 * Ka * (2 / √m + 8 * |Cl|)) * (3 + |Cδ|) * J ^ (-(3 * ν₂ / 20)) := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = min c 1200 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = J ^ (-c₁) := ⟨_, rfl⟩
  have hcA : J ^ (-c) ≤ A := by
    rw [hA]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by rw [hc₁, neg_le_neg_iff]; exact min_le_left _ _)
  have hrA : ∀ k : ℕ, 6 ≤ k → (r ^ k)⁻¹ ≤ A := by
    intro k hk
    rw [hA]
    refine (inv_pow_le_rpow hJ hr k).trans (Real.rpow_le_rpow_of_exponent_le hJ ?_)
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have : c₁ ≤ 1200 := hc₁ ▸ min_le_right _ _
    linarith
  have h800 : J ^ (800 : ℝ) * (r ^ 10)⁻¹ ≤ A := by
    refine (mul_le_mul_of_nonneg_left (inv_pow_le_rpow hJ hr 10) (by positivity)).trans ?_
    rw [hA]
    refine rpow_mul_rpow_le hJ ?_
    have : c₁ ≤ 1200 := hc₁ ▸ min_le_right _ _
    push_cast
    linarith
  have heₑ : |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹) ≤ 2 * |Cl| * A := by
    have := mul_le_mul_of_nonneg_left (add_le_add hcA h800) (abs_nonneg Cl)
    linarith
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  have p1 : r ^ 2 * (2 * (r ^ 20)⁻¹) ≤ 2 * A := by
    have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hr
    have e : r ^ 2 * (2 * (r ^ 20)⁻¹) = 2 * (r ^ 18)⁻¹ := by field_simp
    rw [e]
    linarith [hrA 18 (by norm_num)]
  have p2 : |Cl| * J ^ (-c) ≤ |Cl| * A := mul_le_mul_of_nonneg_left hcA (abs_nonneg _)
  have p4 : (r ^ 10)⁻¹ / √m / (1 / 2) ≤ 2 * A / √m := by
    have e : (r ^ 10)⁻¹ / √m / (1 / 2) = 2 * (r ^ 10)⁻¹ / √m := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [hrA 10 (by norm_num)]) hsm.le
  have p4' := mul_le_mul_of_nonneg_left p4 hKa
  have p5 := mul_le_mul_of_nonneg_left heₑ hKa
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 2 + 10 * |Cl| + 2 * Ka * (2 / √m + 8 * |Cl|) := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hinner : r ^ 2 * (2 * (r ^ 20)⁻¹) + (|Cl| * J ^ (-c) + |Cl| * J ^ (-c) +
      (2 / (1 / 2) * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹)) +
        2 * Ka * ((r ^ 10)⁻¹ / √m / (1 / 2) + |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹) / (1 / 2) ^ 2))) ≤
      A * C2 := by
    have e1 : r ^ 2 * (2 * (r ^ 20)⁻¹) + (|Cl| * J ^ (-c) + |Cl| * J ^ (-c) +
        (2 / (1 / 2) * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹)) +
          2 * Ka * ((r ^ 10)⁻¹ / √m / (1 / 2) + |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹) / (1 / 2) ^ 2))) =
        r ^ 2 * (2 * (r ^ 20)⁻¹) + 2 * (|Cl| * J ^ (-c)) + 4 * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹)) +
          2 * (Ka * ((r ^ 10)⁻¹ / √m / (1 / 2))) + 8 * (Ka * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * (r ^ 10)⁻¹))) := by
      ring
    have e2 : A * C2 = 2 * A + 2 * (|Cl| * A) + 4 * (2 * |Cl| * A) + 2 * (Ka * (2 * A / √m)) +
        8 * (Ka * (2 * |Cl| * A)) := by
      rw [hC2]; ring
    rw [e1, e2]
    linarith only [p1, p2, heₑ, p4', p5]
  have hδ' : 3 * J ^ (ν₂ / 20) + δ ≤ (3 + |Cδ|) * J ^ (ν₂ / 20) := by
    have h1 : J ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
    have h2 : 1 ≤ J ^ (ν₂ / 20) := Real.one_le_rpow hJ (by positivity)
    have h4 : Cδ * J ^ (-(1 / 4 : ℝ)) ≤ |Cδ| * J ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h5 : |Cδ| * J ^ (-(1 / 4 : ℝ)) ≤ |Cδ| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : δ ≤ |Cδ| := by linarith
    nlinarith [abs_nonneg Cδ]
  rw [← hC2, ← mul_add]
  have hK0 : 0 ≤ |CK| * J ^ (6 * (2 * ν₁)) := by positivity
  calc |CK| * J ^ (6 * (2 * ν₁)) * _ * (3 * J ^ (ν₂ / 20) + δ) ≤
        |CK| * J ^ (6 * (2 * ν₁)) * (A * C2) * ((3 + |Cδ|) * J ^ (ν₂ / 20)) := by
        gcongr
        have : 0 ≤ A := by rw [hA]; positivity
        exact mul_nonneg hK0 (mul_nonneg this hC20)
    _ = |CK| * C2 * (3 + |Cδ|) * (J ^ (6 * (2 * ν₁)) * A * J ^ (ν₂ / 20)) := by ring
    _ ≤ |CK| * C2 * (3 + |Cδ|) * J ^ (-(3 * ν₂ / 20)) := by
        gcongr
        rw [hA]
        refine (mul_le_mul_of_nonneg_right (rpow_mul_rpow_le (q := -c₁) hJ le_rfl) (by positivity)).trans ?_
        refine rpow_mul_rpow_le hJ ?_
        have : 10 * ν₂ ≤ c₁ := hc₁ ▸ le_min hc (by linarith)
        linarith

/-- The term of the energy change of the imaginary block (`T3`). -/
lemma numErr_t3_le {M : ℕ} {r J ν₁ ν₂ CK : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (h12 : 200 * ν₁ ≤ ν₂)
    (hν₂s : ν₂ ≤ 1 / 1000) :
    |CK| * J ^ (6 * (2 * ν₁)) * (M * ((r ^ 10)⁻¹ * ((etaOf J)⁻¹ * (etaOf J)⁻¹))) ≤
      |CK| * M * J ^ (-(3 * ν₂ / 20)) := by
  have hJ0 : 0 < J := by linarith
  have he : (etaOf J)⁻¹ = J ^ (12 : ℝ) := by
    unfold etaOf
    rw [Real.rpow_neg hJ0.le, inv_inv]
  rw [he]
  have k : J ^ (6 * (2 * ν₁)) * ((r ^ 10)⁻¹ * (J ^ (12 : ℝ) * J ^ (12 : ℝ))) ≤ J ^ (-(3 * ν₂ / 20)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_pow_le_rpow hJ hr 10) (by positivity))
      (by positivity)).trans ?_
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    refine Real.rpow_le_rpow_of_exponent_le hJ ?_
    push_cast
    linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  calc |CK| * J ^ (6 * (2 * ν₁)) * (M * ((r ^ 10)⁻¹ * (J ^ (12 : ℝ) * J ^ (12 : ℝ)))) =
      |CK| * M * (J ^ (6 * (2 * ν₁)) * ((r ^ 10)⁻¹ * (J ^ (12 : ℝ) * J ^ (12 : ℝ)))) := by ring
    _ ≤ |CK| * M * J ^ (-(3 * ν₂ / 20)) := by gcongr

/-- The term of the boundary comparison (`T4`). -/
lemma numErr_t4_le {J ν₁ ν₂ δ Cδ CK : ℝ} (hJ : 1 ≤ J) (h12 : 200 * ν₁ ≤ ν₂) (hν₂s : ν₂ ≤ 1 / 1000)
    (hδ : δ ≤ Cδ * J ^ (-(1 / 4 : ℝ))) :
    |CK| * J ^ (6 * (2 * ν₁)) * δ ≤ |CK| * |Cδ| * J ^ (-(3 * ν₂ / 20)) := by
  have hJ0 : 0 < J := by linarith
  have h1 : δ ≤ |Cδ| * J ^ (-(1 / 4 : ℝ)) := hδ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc |CK| * J ^ (6 * (2 * ν₁)) * δ ≤ |CK| * J ^ (6 * (2 * ν₁)) * (|Cδ| * J ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |CK| * |Cδ| * (J ^ (6 * (2 * ν₁)) * J ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ |CK| * |Cδ| * J ^ (-(3 * ν₂ / 20)) := by
        gcongr
        exact rpow_mul_rpow_le hJ (by linarith)

/-- **The numerics of piece (b)**. -/
lemma numErr_le {M : ℕ} {r J ν₁ ν₂ δ Cδ CK Cl c Ka m : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r)
    (hν₂ : 0 < ν₂) (h12 : 200 * ν₁ ≤ ν₂) (hν₂s : ν₂ ≤ 1 / 1000) (hc : 10 * ν₂ ≤ c) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ Cδ * J ^ (-(1 / 4 : ℝ))) (hKa : 0 ≤ Ka) (hm : 0 < m)
    (hbig : 2 * numConst M Cδ CK Cl Ka m ≤ J ^ (ν₂ / 20)) :
    numErr M r J ν₁ ν₂ (J ^ (-(ν₂ / 10)) / 2) δ CK Cl c Ka m ≤ J ^ (-(ν₂ / 10)) := by
  have hJ0 : 0 < J := by linarith
  have hT1 := numErr_t1_le (M := M) (ν₁ := ν₁) hJ hr (by linarith) (show 3 * ν₂ / 20 ≤ 1200 by linarith)
  have hT2 := numErr_t2_le (CK := CK) (Cl := Cl) hJ hr hν₂ h12 hν₂s hc hδ0 hδ hKa hm
  have hT3 := numErr_t3_le (M := M) (CK := CK) hJ hr h12 hν₂s
  have hT4 := numErr_t4_le (CK := CK) hJ h12 hν₂s hδ
  have hX : J ^ (-(3 * ν₂ / 20)) = J ^ (-(ν₂ / 20)) * J ^ (-(ν₂ / 10)) := by
    rw [← Real.rpow_add hJ0]
    congr 1
    ring
  have hsmall : numConst M Cδ CK Cl Ka m * J ^ (-(ν₂ / 20)) ≤ 1 / 2 := by
    have hp : 0 < J ^ (ν₂ / 20) := Real.rpow_pos_of_pos hJ0 _
    rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hXp : 0 < J ^ (-(ν₂ / 10)) := Real.rpow_pos_of_pos hJ0 _
  have htot : numConst M Cδ CK Cl Ka m * J ^ (-(3 * ν₂ / 20)) ≤ J ^ (-(ν₂ / 10)) / 2 := by
    rw [hX, ← mul_assoc]
    nlinarith
  have e : numConst M Cδ CK Cl Ka m * J ^ (-(3 * ν₂ / 20)) = 4000 * (M : ℝ) ^ 2 * J ^ (-(3 * ν₂ / 20)) +
      |CK| * (2 + 10 * |Cl| + 2 * Ka * (2 / √m + 8 * |Cl|)) * (3 + |Cδ|) * J ^ (-(3 * ν₂ / 20)) +
      |CK| * M * J ^ (-(3 * ν₂ / 20)) + |CK| * |Cδ| * J ^ (-(3 * ν₂ / 20)) := by
    rw [numConst]
    ring
  unfold numErr
  linarith only [hT1, hT2, hT3, hT4, htot, e]

variable {M : ℕ}

/-- **The assertion at one level** on `goodSet` with `ε = J^{-ν₂/10}/2`, `δ = |C_δ|J^{-1/4}` (Proposition 15.2), from the inputs'
data,
for a level `j` of `r` with `J^{ν₁} ≥ 2` and `J^{ν₂/20} ≥ 2 numConst`. -/
lemma level_assertion_final {h : Mat M} {μc : MeasureTheory.Measure Cond} {B : ℝ} {j r : ℕ}
    {cD ν ν₁ ν₂ a b lo hi Cδ CK Cl c Ka Csupp : ℝ} {Lf : List (R3 → ℝ)}
    {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ}
    (hh : h ∈ goodSet M (meshQ r (lengthJ M B j) ν₁ (energyMesh a b r) (siteBall (Csupp * r))
      (siteBall (r * lengthJ M B j ^ ν₁)) Lf (dofOf μc M (lengthJ M B j))) ((r ^ 2)⁻¹) (etaOf (lengthJ M B j))
      (lengthJ M B j ^ (-(ν₂ / 10)) / 2) a b (|Cδ| * lengthJ M B j ^ (-(1 / 4 : ℝ))) (siteBall (Csupp * r)))
    (hlev : IsLevelOf M B r j) (hJ : 1 ≤ lengthJ M B j) (hJν : 2 ≤ lengthJ M B j ^ ν₁)
    (hbig : 2 * numConst M Cδ CK Cl Ka (min (4 - a ^ 2) (4 - b ^ 2)) ≤ lengthJ M B j ^ (ν₂ / 20))
    (hrow : RowExponents cD ν ν₁ ν₂) (hcD : cD ≤ c) (ha₀ : -2 < a) (hab : a ≤ b) (hb₀ : b < 2)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    (hLf : ∀ f ∈ Lf, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (lengthJ M B j ^ ν₁) ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M B j ^ ν₁)
    (hC4 : ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall 0 (lengthJ M B j ^ ν₁) →
      (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M B j ^ ν₁) →
      Cont4 lo hi (lengthJ M B j ^ (-(2 * ν₁))) (CK * lengthJ M B j ^ (6 * (2 * ν₁))) f)
    (hlim : ∀ E ∈ Set.Icc a b, IsCoeffLimit μc M B E (aM E) (ρM E))
    (hlimit : ∀ E ∈ Set.Icc a b, ∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      IsCoeffMatrixJ (inputLaw μc) sol E (lengthJ M B j) A →
      matOpNorm (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E (lengthJ M B j)) A -
          diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) + matOpNorm (A - aM E) +
          |massJ (inputLaw μc) sol E (lengthJ M B j) - ρM E| ≤ Cl * lengthJ M B j ^ (-c) ∧
        |massJ (inputLaw μc) sol E (lengthJ M B j) - ρM E| ≤ Cl * lengthJ M B j ^ (-(1 / 4 : ℝ)))
    (hen : ∀ E ∈ Set.Icc a b, ∀ E' ∈ Set.Icc a b, ∀ j : ℕ,
      matOpNorm (aM E - aM E') + |ρM E - ρM E'| ≤ Cl * (lengthJ M B j ^ (-c) + lengthJ M B j ^ (800 : ℝ) * |E - E'|))
    (hLw : ∀ E ∈ Set.Icc a b, ∀ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E (lengthJ M B j) D →
        IsLoewnerBetween lo hi D)
    (hρ : ∀ E ∈ Set.Icc a b, 1 / 2 ≤ ρM E) (ha : ∀ E ∈ Set.Icc a b, matOpNorm (aM E) ≤ Ka)
    (hlag : ∀ E' ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
      ∃ B₁ B₂ : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E' x y B₁ ∧
        IsBoundaryBlock Φ E' y x B₂ ∧ matOpNorm ((2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) ≤ 3 * lengthJ M B j ^ (ν₂ / 20)) :
    let J := lengthJ M B j
    ∀ E ∈ Set.Icc a b,
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D) ∧
        ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D →
        ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
        ∀ f ∈ Lf,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            let T : Hil M →L[ℂ] Hil M := Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
              siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)
            matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M T x y -
                rowSolutionPair D r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
              J ^ (-(ν₂ / 10)) := by
  obtain ⟨hν₂, hν₂c, hν₁, -, -, h20⟩ := hrow
  have hJ0 : 0 < lengthJ M B j := by linarith
  have hr200 : lengthJ M B j ^ (200 : ℝ) ≤ r := hlev.1
  have hJr1 : lengthJ M B j ≤ r :=
    (Real.self_le_rpow_of_one_le hJ (by norm_num)).trans hr200
  have hJν1 : lengthJ M B j ^ ν₁ ≤ lengthJ M B j := by
    refine (Real.rpow_le_rpow_of_exponent_le hJ (show ν₁ ≤ 1 by linarith [lt_min_iff.1 hν₂c])).trans_eq ?_
    exact Real.rpow_one _
  have hr2 : 2 ≤ (r : ℝ) := by linarith
  have hJr : 2 * lengthJ M B j ^ ν₁ ≤ (r : ℝ) ^ 18 := by
    have : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hKa : 0 ≤ Ka := (by unfold matOpNorm; exact norm_nonneg _ : (0 : ℝ) ≤ matOpNorm (aM a)).trans
    (ha a ⟨le_rfl, hab⟩)
  refine level_assertion_of_data hh hr2 hJ hJν hJr hν₁ ha₀ hab hb₀ hΦ hLf hC4 hlim hlimit hen hLw hρ ha hlag ?_
  have hmin := lt_min_iff.1 hν₂c
  exact numErr_le hJ hr200 hν₂ (by linarith) (by linarith [hmin.2]) (by linarith [hmin.1])
    (by positivity) le_rfl hKa (QD.Lib.RandomLocalCore.min_four_sub_sq_pos ha₀ hab hb₀) (by simpa only [numConst, abs_abs] using hbig)


/-- **Large scales have large levels**: `X^{200B} ≤ r < J^{200B}` gives `X < J`. -/
lemma lt_lengthJ_of_level {B r X : ℝ} {j : ℕ} (hB : 0 < B) (hX : 0 ≤ X) (hlev : IsLevelOf M B r j)
    (hr : X ^ (200 * B) ≤ r) : X < lengthJ M B j := by
  have hJ0 : 0 < lengthJ M B j := by rw [QD.Lib.BulkInterval.lengthJ_eq_exp]; exact Real.exp_pos _
  exact (Real.rpow_lt_rpow_iff hX hJ0.le (by positivity)).1 (hr.trans_lt hlev.2)

end QD.Rowslattice
