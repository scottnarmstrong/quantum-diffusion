module

public import QD.Proofs.M11Averages.Range
public import QD.Lib.M11CorrectorFields.Radius

/-!
# Lemma 16.10: the polynomials in the differences as local operators (§16.6, proof of Lemma 16.9)

Each operator of the construction acting on lattice fields, with its range and its `ℓ²` bound on finitely supported fields
(`HasRange`, `HasL2Bound`), so that `local_le` gives its local bound:
* `opPhi`: `Φ_R(𝓛)` on scalars, range `4R`, bound `1` ("the quotient has modulus at most one");
* `opPot`: the potential `Υ_R(𝓛)∂*` of the edge part, range `4R + 1`, bound `R²/3` (16.24);
* `opGrad`: `∂Υ_R(𝓛)` on scalars (the field `Σ_0`), range `4R + 1`, bound `R²/3` (16.24);
* `opFlux`: `Υ_R(𝓛)(∂_k y_l - ∂_l y_k)` (the tensors `Σ_i`), range `4R + 1`, bound `4R²`;
* `opRes`: `Φ_R(𝓛)y + ∂Υ_R(𝓛)∂*y` (the edge part of `Y_i`, by (16.29)), range `4R + 2`, bound `4`;
* `opProj`: `𝒫_R`, range `4R + 2`, bound `1` ("`𝒫_R` is a contraction").
-/

@[expose] public section

open MeasureTheory Polynomial

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields

variable {R : ℕ}

lemma suppIn_kUps (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : SuppIn (4 * R) (kUps R) :=
  (suppIn_aeval _).mono (by have := natDegree_upsilonRPoly_le hdeg; omega)

lemma suppIn_kPhi (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : SuppIn (4 * R) (kPhi R) :=
  (suppIn_aeval _).mono (by omega)

lemma memLp_comp {κ : Type*} {S : Finset Site} {g : Site → κ → ℝ} (hg : ∀ x ∉ S, ∀ c, g x c = 0) (c : κ) :
    MemLp (fun x => g x c) 2 (Measure.count : Measure Site) :=
  memLp_of_supp fun x hx => hg x hx c

lemma sum_unit (f : Unit → ℝ) : ∑ c, f c = f () := by
  rw [Fintype.sum_unique]

/-! ### `Φ_R(𝓛)` -/

/-- `Φ_R(𝓛)` on scalar lattice fields. -/
noncomputable def opPhi (R : ℕ) : (Site → Unit → ℝ) → Site → Unit → ℝ :=
  fun g x _ => actL (kPhi R) (fun y => g y ()) x

lemma hasRange_opPhi (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opPhi R) (4 * R) := fun f g x h => by
  funext _
  exact actL_congr (suppIn_kPhi hdeg) fun y hy => by rw [h y hy]

lemma l2_opPhi (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    HasL2Bound (opPhi R) 1 := fun S g hg => by
  have hm := memLp_comp hg ()
  refine ⟨fun _ => memLp_actL _ hm, ?_⟩
  rw [sum_unit, sum_unit, one_mul]
  refine integral_sq_act_le latSh_zero latSh_add latSh_mp (fun t h0 h12 => ?_) hm
  have := phi_mem hR hpoly h0 h12
  rw [abs_le]
  constructor <;> linarith

/-! ### The potential -/

/-- The potential `Υ_R(𝓛)∂*` of the edge part. -/
noncomputable def opPot (R : ℕ) : (Site → Option (Fin 3) → ℝ) → Site → Unit → ℝ :=
  fun g x _ => actL (kUps R) (∑ j, actL (dB j) fun y => g y (some j)) x

lemma opPot_eq (g : Site → Option (Fin 3) → ℝ) (x : Site) (u : Unit) :
    opPot R g x u = ∑ j, actL (kUps R * dB j) (fun y => g y (some j)) x := by
  simp only [opPot, map_sum, Finset.sum_apply, map_mul, Module.End.mul_apply]

lemma hasRange_opPot (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opPot R) (4 * R + 1) := fun f g x h => by
  funext u
  rw [opPot_eq, opPot_eq]
  exact Finset.sum_congr rfl fun j _ =>
    actL_congr ((suppIn_kUps hdeg).mul (suppIn_dB j)) fun y hy => by rw [h y hy]

lemma l2_opPot (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    HasL2Bound (opPot R) ((R : ℝ) ^ 2 / 3) := fun S g hg => by
  have hm : ∀ j, MemLp (fun x => g x (some j)) 2 (Measure.count : Measure Site) := fun j => memLp_comp hg (some j)
  refine ⟨fun _ => memLp_actL _ (memLp_finsetSum' _ fun j _ => memLp_actL _ (hm j)), ?_⟩
  rw [sum_unit, Fintype.sum_option]
  have h := int_ups_div hR h0R hpoly (v := fun x j => g x (some j)) hm
  have h0 : 0 ≤ ∫ x, g x none ^ 2 ∂(Measure.count : Measure Site) := integral_nonneg fun x => sq_nonneg _
  have hR0 : (0 : ℝ) ≤ (R : ℝ) ^ 2 / 3 := by positivity
  refine h.trans ?_
  nlinarith

/-! ### `∂Υ_R(𝓛)` -/

/-- `∂Υ_R(𝓛)` on scalar lattice fields. -/
noncomputable def opGrad (R : ℕ) : (Site → Unit → ℝ) → Site → Fin 3 → ℝ :=
  fun g x i => actL (dF i * kUps R) (fun y => g y ()) x

lemma hasRange_opGrad (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opGrad R) (4 * R + 1) := fun f g x h => by
  funext i
  exact actL_congr (((suppIn_dF i).mul (suppIn_kUps hdeg)).mono (s := 4 * R + 1) (by omega)) fun y hy => by rw [h y hy]

lemma l2_opGrad (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    HasL2Bound (opGrad R) ((R : ℝ) ^ 2 / 3) := fun S g hg => by
  have hm := memLp_comp hg ()
  refine ⟨fun _ => memLp_actL _ hm, ?_⟩
  rw [sum_unit]
  exact sum_int_grad_ups hR h0R hpoly hm

/-! ### The flux tensors -/

/-- `Υ_R(𝓛)(∂_k y_l - ∂_l y_k)`. -/
noncomputable def opFlux (R : ℕ) : (Site → Fin 3 → ℝ) → Site → Fin 3 × Fin 3 → ℝ :=
  fun y x kl => actL (kUps R * dF kl.1) (fun z => y z kl.2) x - actL (kUps R * dF kl.2) (fun z => y z kl.1) x

lemma hasRange_opFlux (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opFlux R) (4 * R + 1) := fun f g x h => by
  funext kl
  simp only [opFlux]
  rw [actL_congr ((suppIn_kUps hdeg).mul (suppIn_dF kl.1)) (g := fun z => g z kl.2) fun y hy => by rw [h y hy],
    actL_congr ((suppIn_kUps hdeg).mul (suppIn_dF kl.2)) (g := fun z => g z kl.1) fun y hy => by rw [h y hy]]

lemma l2_opFlux (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    HasL2Bound (opFlux R) (4 * (R : ℝ) ^ 2) := fun S y hy => by
  have hm : ∀ j, MemLp (fun x => y x j) 2 (Measure.count : Measure Site) := fun j => memLp_comp hy j
  have ha : ∀ k l, MemLp (fun x => actL (kUps R * dF k) (fun z => y z l) x) 2 (Measure.count : Measure Site) := fun k l => memLp_actL _ (hm l)
  refine ⟨fun kl => (ha kl.1 kl.2).sub (ha kl.2 kl.1), ?_⟩
  set m : ℝ := (R : ℝ) ^ 2 / 3
  have hb : ∀ k l, ∫ x, actL (kUps R * dF k) (fun z => y z l) x ^ 2 ∂(Measure.count : Measure Site) ≤ m * ∫ x, y x l ^ 2 ∂(Measure.count : Measure Site) :=
    fun k l => int_ups_grad hR h0R hpoly k (hm l)
  have hsq : ∀ k l, ∫ x, (actL (kUps R * dF k) (fun z => y z l) x - actL (kUps R * dF l) (fun z => y z k) x) ^ 2 ∂(Measure.count : Measure Site) ≤
      2 * ∫ x, actL (kUps R * dF k) (fun z => y z l) x ^ 2 ∂(Measure.count : Measure Site) +
        2 * ∫ x, actL (kUps R * dF l) (fun z => y z k) x ^ 2 ∂(Measure.count : Measure Site) := fun k l => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((ha k l).integrable_sq.const_mul _)
      ((ha l k).integrable_sq.const_mul _)]
    refine integral_mono ((ha k l).sub (ha l k)).integrable_sq (((ha k l).integrable_sq.const_mul _).add
      ((ha l k).integrable_sq.const_mul _)) fun x => ?_
    simp only
    nlinarith [sq_nonneg (actL (kUps R * dF k) (fun z => y z l) x + actL (kUps R * dF l) (fun z => y z k) x)]
  rw [Fintype.sum_prod_type]
  simp only [opFlux]
  have hV : ∀ j, 0 ≤ ∫ x, y x j ^ 2 ∂(Measure.count : Measure Site) := fun j => integral_nonneg fun x => sq_nonneg _
  simp only [Fin.sum_univ_three] at hsq hb hV ⊢
  have e : 4 * (R : ℝ) ^ 2 = 12 * m := by ring
  rw [e]
  have hm0 : 0 ≤ m := by positivity
  linarith [hsq 0 0, hsq 0 1, hsq 0 2, hsq 1 0, hsq 1 1, hsq 1 2, hsq 2 0, hsq 2 1, hsq 2 2,
    hb 0 0, hb 0 1, hb 0 2, hb 1 0, hb 1 1, hb 1 2, hb 2 0, hb 2 1, hb 2 2]

/-! ### The edge part of `Y_i` and `𝒫_R` -/

/-- `∂_jΥ_R(𝓛)∂*v`. -/
noncomputable def projE (R : ℕ) (v : Site → Fin 3 → ℝ) (j : Fin 3) : Site → ℝ :=
  actL (dF j * kUps R) (∑ l, actL (dB l) fun z => v z l)

lemma projE_eq (v : Site → Fin 3 → ℝ) (j : Fin 3) (x : Site) :
    projE R v j x = ∑ l, actL (dF j * kUps R * dB l) (fun z => v z l) x := by
  simp only [projE, map_sum, Finset.sum_apply, map_mul, Module.End.mul_apply]

lemma projE_congr (hdeg : (phiRPoly R).natDegree ≤ 2 * R) {v w : Site → Fin 3 → ℝ} {x : Site}
    (h : ∀ y, supDist x y ≤ 4 * R + 2 → v y = w y) (j : Fin 3) : projE R v j x = projE R w j x := by
  rw [projE_eq, projE_eq]
  refine Finset.sum_congr rfl fun l _ => actL_congr ((((suppIn_dF j).mul (suppIn_kUps hdeg)).mul (suppIn_dB l)).mono
    (s := 4 * R + 2) (by omega)) fun y hy => by rw [h y hy]

lemma l2_projE (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {v : Site → Fin 3 → ℝ}
    (hv : ∀ j, MemLp (fun x => v x j) 2 (Measure.count : Measure Site)) :
    (∀ j, MemLp (projE R v j) 2 (Measure.count : Measure Site)) ∧ ∑ j, ∫ x, projE R v j x ^ 2 ∂(Measure.count : Measure Site) ≤ ∑ j, ∫ x, v x j ^ 2 ∂(Measure.count : Measure Site) :=
  ⟨fun _ => memLp_actL _ (memLp_finsetSum' _ fun l _ => memLp_actL _ (hv l)),
    sum_integral_sq_projR_le latSh_zero latSh_add latSh_mp hR h0R hpoly hv⟩

/-- `Φ_R(𝓛)y + ∂Υ_R(𝓛)∂*y`. -/
noncomputable def opRes (R : ℕ) : (Site → Fin 3 → ℝ) → Site → Fin 3 → ℝ :=
  fun y x j => actL (kPhi R) (fun z => y z j) x + projE R y j x

lemma hasRange_opRes (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opRes R) (4 * R + 2) := fun f g x h => by
  funext j
  simp only [opRes]
  rw [projE_congr hdeg h j, actL_congr ((suppIn_kPhi hdeg).mono (s := 4 * R + 2) (by omega)) (g := fun z => g z j)
    fun y hy => by rw [h y hy]]

lemma l2_opRes (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) : HasL2Bound (opRes R) 4 := fun S y hy => by
  have hm : ∀ j, MemLp (fun x => y x j) 2 (Measure.count : Measure Site) := fun j => memLp_comp hy j
  obtain ⟨hPm, hPb⟩ := l2_projE hR h0R hpoly hm
  have hΦm : ∀ j, MemLp (actL (kPhi R) fun z => y z j) 2 (Measure.count : Measure Site) := fun j => memLp_actL _ (hm j)
  have hΦb : ∀ j, ∫ x, actL (kPhi R) (fun z => y z j) x ^ 2 ∂(Measure.count : Measure Site) ≤ ∫ x, y x j ^ 2 ∂(Measure.count : Measure Site) := fun j =>
    integral_sq_act_le latSh_zero latSh_add latSh_mp (fun t h0 h12 => by
      have := phi_mem hR hpoly h0 h12
      rw [abs_le]
      constructor <;> linarith) (hm j)
  refine ⟨fun j => (hΦm j).add (hPm j), ?_⟩
  have hsq : ∀ j, ∫ x, opRes R y x j ^ 2 ∂(Measure.count : Measure Site) ≤
      2 * ∫ x, actL (kPhi R) (fun z => y z j) x ^ 2 ∂(Measure.count : Measure Site) + 2 * ∫ x, projE R y j x ^ 2 ∂(Measure.count : Measure Site) := fun j => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hΦm j).integrable_sq.const_mul _)
      ((hPm j).integrable_sq.const_mul _)]
    refine integral_mono ((hΦm j).add (hPm j)).integrable_sq (((hΦm j).integrable_sq.const_mul _).add
      ((hPm j).integrable_sq.const_mul _)) fun x => ?_
    simp only [opRes]
    nlinarith [sq_nonneg (actL (kPhi R) (fun z => y z j) x - projE R y j x)]
  simp only [Fin.sum_univ_three] at hsq hΦb hPb ⊢
  linarith [hsq 0, hsq 1, hsq 2, hΦb 0, hΦb 1, hΦb 2]

/-- `𝒫_R` on lattice fields. -/
noncomputable def opProj (R : ℕ) : (Site → Option (Fin 3) → ℝ) → Site → Option (Fin 3) → ℝ :=
  fun g x c => match c with
    | some j => projE R (fun z l => g z (some l)) j x
    | none => g x none

lemma hasRange_opProj (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : HasRange (opProj R) (4 * R + 2) := fun f g x h => by
  funext c
  rcases c with _ | j
  · exact congrFun (h x (by simp [supDist])) none
  · exact projE_congr hdeg (fun y hy => by rw [h y hy]) j

lemma l2_opProj (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) : HasL2Bound (opProj R) 1 := fun S g hg => by
  have hm : ∀ j, MemLp (fun x => g x (some j)) 2 (Measure.count : Measure Site) := fun j => memLp_comp hg (some j)
  obtain ⟨hPm, hPb⟩ := l2_projE hR h0R hpoly (v := fun z l => g z (some l)) hm
  refine ⟨fun c => ?_, ?_⟩
  · rcases c with _ | j
    · exact memLp_comp hg none
    · exact hPm j
  · rw [Fintype.sum_option, Fintype.sum_option, one_mul]
    exact add_le_add le_rfl hPb

end QD.M11Averages
