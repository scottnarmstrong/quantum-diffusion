module

public import QD.Statements.M11.EnergySplitClaim
public import QD.Statements.M1.M1Variational
public import QD.Lib.Cplx
public import QD.Lib.SmoothForm
public import QD.Lib.Folding

/-!
# Claim `EnergySplitClaim`: the splits (16.10) and (16.12) (proof of Lemma 16.5, §16.3)

(16.10) is (5.46) with `Ψ = Id` (from Lemma 5.11), multiplied by `τ = J⁻²`. The other clause is the
Dirichlet form of the cube walk, each internal bond counted once. For `n = 0` the cube is empty and both sides vanish.
-/

public section

open scoped Matrix ComplexConjugate

open QD.Lib.Cplx

namespace QD.EnergySplitClaim

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A sum over the internal bonds as a sum over sites and directions. -/
lemma sum_bonds_eq_sum_dir (F : Λ → Λ → ℝ) :
    ∑ p ∈ QD.Lib.Smooth.bonds Λ, F p.1 p.2 =
      ∑ x : Λ, ∑ i : Fin 3, if h : x.1 + coordVec i ∈ Λ then F x ⟨x.1 + coordVec i, h⟩ else 0 := by
  rw [QD.Lib.Smooth.bonds, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ i : Fin 3, (if h : x.1 + coordVec i ∈ Λ then F x ⟨x.1 + coordVec i, h⟩ else 0) =
      ∑ y : Λ, if y.1 = x.1 + coordVec i then F x y else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨x.1 + coordVec i, h⟩]
      · exact (ite_eq_left rfl).symm
      · exact fun y _ hy => ite_eq_right fun e => hy (Subtype.ext e)
      · simp
    · refine (Finset.sum_eq_zero fun y _ => ite_eq_right fun e => h ?_).symm
      rw [← e]
      exact y.2
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i, ite_eq_left hi]
    · intro j _ hj
      refine ite_eq_right fun e => hj ?_
      have h2 := congrFun (add_left_cancel (e.symm.trans hi)) j
      by_contra hne
      rw [coordVec, coordVec, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
      exact one_ne_zero h2
    · simp
  · exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h ⟨i, e⟩).symm

/-- The Dirichlet form of the walk on real vectors, each internal bond counted once. -/
lemma walk_dirichlet {cf : Cond} (h0 : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (v : Λ → ℝ) :
    v ⬝ᵥ ((1 - walkMatrix cf Λ) *ᵥ v) =
      ∑ x : Λ, ∑ i : Fin 3, if h : x.1 + coordVec i ∈ Λ then cf x.1 i * (v ⟨x.1 + coordVec i, h⟩ - v x) ^ 2 else 0 := by
  have h1 : v ⬝ᵥ ((1 - walkMatrix cf Λ) *ᵥ v) =
      ∑ p ∈ QD.Lib.Smooth.bonds Λ, walkMatrix cf Λ p.1 p.2 * (v p.2 - v p.1) ^ 2 := by
    have h := QD.Lib.Smooth.walk_form (QD.Lib.Smooth.isWalk_walkMatrix (Λ := Λ) cf h0 hdeg)
      (fun x => (v x : ℂ)) (fun x => (v x : ℂ))
    have hstar : star (fun x => (v x : ℂ)) = fun x => (v x : ℂ) := by
      funext x
      exact Complex.conj_ofReal _
    have hc : 1 - cplx (walkMatrix cf Λ) = cplx (1 - walkMatrix cf Λ) := by rw [cplx_sub, cplx_one]
    rw [hstar, hc, cplx_form] at h
    apply Complex.ofReal_injective
    rw [h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.ofReal_sub, Complex.conj_ofReal, sq, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [h1, sum_bonds_eq_sum_dir fun x y => walkMatrix cf Λ x y * (v y - v x) ^ 2]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have hne : x ≠ ⟨x.1 + coordVec i, h⟩ := by
      intro e
      have h2 := congrFun (congrArg Subtype.val e) i
      simp [coordVec] at h2
    rw [walkMatrix, ite_eq_right hne, QD.Lib.Folding.bond_up]
  · rfl

/-- At `Ψ = Id` the minimum of (5.46) is the energy form `ℰ_τ`. -/
lemma generalMinForm_one {S : Matrix Λ Λ ℝ} {τ : ℝ} (hA : IsUnit (1 - S + τ • (1 : Matrix Λ Λ ℝ))) :
    generalMinForm S τ (cplx 1) = energyForm S τ 0 := by
  have hu := isUnit_cplx hA
  rw [cplx_add, cplx_sub, cplx_smul, cplx_one] at hu
  have h1 : 1 - cplx S + ((0 : ℝ) : ℂ) • 1 = (1 - cplx S + (τ : ℂ) • 1) - (τ : ℂ) • 1 := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_right]
  rw [generalMinForm, energyForm, cplx_one, h1, zero_add, Matrix.sub_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The claim `EnergySplitClaim` from Lemma 5.11. -/
theorem proof : QD.M1Variational.Stmt → QD.EnergySplitClaim.Stmt := by
  intro hMV cstar hc0 hc12 cf hlow hdeg a n J hJ Λ S τ ℰ split
  have h0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hlow x j)
  refine ⟨fun u => ?_, fun v => walk_dirichlet h0 hdeg v⟩
  have hτ : 0 < τ := zpow_pos (zero_lt_one.trans_le hJ) _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty Λ := ⟨fun x => by
      have h := Finset.mem_Icc.1 x.2
      have h1 : a 0 + 1 ≤ x.1 0 := h.1 0
      have h2 : x.1 0 ≤ a 0 + n := h.2 0
      omega⟩
    refine ⟨⟨u, ?_⟩, fun v => ?_⟩ <;> simp [split, dotProduct]
  have hbox : IsBox Λ := by
    refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, rfl⟩
    change a i + 1 ≤ a i + n
    omega
  obtain ⟨hA, hf⟩ := (hMV cstar hc0 hc12 Λ hbox cf hlow hdeg τ hτ).1 1 Matrix.PosDef.one
  obtain ⟨hmin, -, hval⟩ := hf u
  have hsplit : ∀ v, split u v = τ * generalMinObjective S τ 1 u v := by
    intro v
    rw [generalMinObjective, Matrix.one_mulVec, mul_add, mul_inv_cancel_left₀ hτ.ne', add_comm]
    change v ⬝ᵥ ((1 - S) *ᵥ v) + ∑ x, ((u x - v x) / J) ^ 2 = _
    rw [dotProduct, dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((u x - v x) / J) ^ 2 = J ^ (-2 : ℤ) * ((u x - v x) * (u x - v x))
    rw [zpow_neg, zpow_ofNat, div_pow, div_eq_inv_mul, sq (u x - v x)]
  have heq : τ * (u ⬝ᵥ (ℰ *ᵥ u)) = τ * generalMinObjective S τ 1 u (generalMinimizer S τ 1 u) := by
    rw [generalMinForm_one hA] at hval
    have h := congrArg Complex.re hval
    rw [Complex.ofReal_re] at h
    rw [h]
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal, ℰ]
    rfl
  refine ⟨⟨_, heq.trans (hsplit _).symm⟩, fun v => ?_⟩
  rw [heq, hsplit]
  exact mul_le_mul_of_nonneg_left (hmin v) hτ.le

end QD.EnergySplitClaim
