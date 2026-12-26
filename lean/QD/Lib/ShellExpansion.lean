module

public import QD.Lib.WindowCalc
public import QD.Lib.CubeVec
public import QD.Lib.L1Shells

/-!
# Library: the calculus on the shell expansion `ψ = ∑_k ((H - E)/δ)^k w_k`

proof of Proposition 22.2 ("By Proposition 19.3(a) … `φ_t = ∑_k e^{-ir²tH}F_k(H)w_k`"). Proposition 19.3 (a) writes
`ψ` as `∑_k T^k w_k` with `T = δ⁻¹(H_{SS} - E)` the compression of `H` to `S = 𝖢_{2l+2}`. Since `H` has `ℓ¹` range one, `T` acts
on vectors supported in `𝖢_m`, `m < 2l + 2`, as `δ⁻¹(H - E)` does, and `F(H) δ⁻¹(H - E) v = (F θ)(H) v` with
`θ(s) = (s - E)/δ` (`QD.Lib.WindowCalc.calc_apply`). Hence `F(H)ψ = ∑_k (F θ^k)(H) w_k` for every window `F`.
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.Lib.ShellExpansion

open QD.Lib.WindowCalc QD.Lib.CubeVec QD.Lib.ExtendCube QD.Lib.ExtendCubeMem QD.Lib.L1Shells

variable {M : ℕ} {H : Mat M} {x₀ : Site} {S : Finset Site}

/-- `u` is supported in the ball `𝖢_m` about `x₀`. -/
@[expose] def SuppIn (x₀ : Site) (m : ℕ) (u : S × Fin M → ℂ) : Prop :=
  ∀ a : S × Fin M, u a ≠ 0 → Site.norm1 (a.1.1 - x₀) ≤ m

/-- `H (u extended by zero) = (H_{SS} u) extended by zero` for `u` supported in `𝖢_m` with `𝖢_{m+1} ⊆ S`. -/
lemma hamOp_ext (hH : IsShellSetting H) {m : ℕ} (hS : ∀ x : Site, Site.norm1 (x - x₀) ≤ m + 1 → x ∈ S)
    {u : S × Fin M → ℂ} (hu : SuppIn x₀ m u) :
    hamOp H ⟨extendCubeVec u, extendCubeVec_mem u⟩ = extendCubeVec (matCompress H S S *ᵥ u) := by
  refine lp.ext (funext fun a => ?_)
  rw [hamOp_eq_tsum hH, tsum_mul_extendCubeVec, extendCubeVec_apply]
  split_ifs with ha
  · rfl
  · refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : u q = 0
    · rw [hq, mul_zero]
    · have h1 := hu q hq
      have h2 : ¬ Site.norm1 (a.1 - x₀) ≤ m + 1 := fun h => ha (hS _ h)
      rw [entry_eq_zero_of_farther hH.2.1 x₀ (a := a) (b := (q.1.1, q.2)) (by simp only; omega), zero_mul]

/-- `δ⁻¹(H_{SS} - E)` maps vectors supported in `𝖢_m` to vectors supported in `𝖢_{m+1}`. -/
lemma suppIn_step (hH : IsShellSetting H) {m : ℕ} {u : S × Fin M → ℂ} (hu : SuppIn x₀ m u) (E δ : ℝ) :
    SuppIn x₀ (m + 1) (((δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1)) *ᵥ u) := by
  intro p hp
  by_contra hfar
  refine hp ?_
  have hup : u p = 0 := by
    by_contra k
    have := hu p k
    omega
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    Pi.smul_apply, hup, smul_zero, sub_zero]
  have h0 : (matCompress H S S *ᵥ u) p = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : u q = 0
    · rw [hq, mul_zero]
    · have h1 := hu q hq
      change H (p.1.1, p.2) (q.1.1, q.2) * u q = 0
      rw [entry_eq_zero_of_farther hH.2.1 x₀ (a := (p.1.1, p.2)) (b := (q.1.1, q.2)) (by simp only; omega), zero_mul]
  rw [h0, smul_zero]

lemma ext_sub (u v : S × Fin M → ℂ) : extendCubeVec (u - v) = extendCubeVec u - extendCubeVec v := by
  rw [sub_eq_add_neg, ext_add, ext_neg, ← sub_eq_add_neg]

lemma ext_sum {ι : Type*} (s : Finset ι) (u : ι → S × Fin M → ℂ) :
    extendCubeVec (∑ i ∈ s, u i) = ∑ i ∈ s, extendCubeVec (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℂ (0 : S × Fin M → ℂ), ext_smul, zero_smul]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ext_add, ih]

variable {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {j₁ j₂ E δ : ℝ}

/-- One step: `G(H) (δ⁻¹(H_{SS} - E) u) = (G θ)(H) u`. -/
lemma calc_step (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {G : ℝ → ℂ} (hG : Window j₁ j₂ G) {m : ℕ}
    (hS : ∀ x : Site, Site.norm1 (x - x₀) ≤ m + 1 → x ∈ S) {u : S × Fin M → ℂ} (hu : SuppIn x₀ m u) :
    Φ G (extendCubeVec (((δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1)) *ᵥ u)) =
      Φ (fun s => G s * (((s - E) / δ : ℝ) : ℂ)) (extendCubeVec u) := by
  have hGs : BddBorel fun s => G s * (s : ℂ) := (hG.mul_continuous Complex.continuous_ofReal).1
  have hmem : extendCubeVec u ∈ (hamOp H).closure.domain := (hamOp H).le_closure.1 (extendCubeVec_mem u)
  have hcl : (hamOp H).closure ⟨extendCubeVec u, hmem⟩ = hamOp H ⟨extendCubeVec u, extendCubeVec_mem u⟩ :=
    ((hamOp H).le_closure.2 rfl).symm
  have h1 := calc_apply hAlg hΦ hG.1 hGs (fun _ => rfl) ⟨extendCubeVec u, hmem⟩
  rw [hcl, hamOp_ext hH hS hu] at h1
  have hc1 : BddBorel fun s => (δ⁻¹ : ℂ) * (G s * (s : ℂ)) := BddBorel.mul ⟨measurable_const, _, fun _ => le_rfl⟩ hGs
  have hc2 : BddBorel fun s => ((δ⁻¹ : ℂ) * -(E : ℂ)) * G s := BddBorel.mul ⟨measurable_const, _, fun _ => le_rfl⟩ hG.1
  have hfun : (fun s => G s * (((s - E) / δ : ℝ) : ℂ)) =
      fun s => (δ⁻¹ : ℂ) * (G s * (s : ℂ)) + ((δ⁻¹ : ℂ) * -(E : ℂ)) * G s := by
    funext s
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [hfun, calc_add hAlg hΦ hc1 hc2, calc_smul hAlg hΦ hGs, calc_smul hAlg hΦ hG.1, ← h1, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ext_smul, ext_sub, ext_smul, map_smul, map_sub, map_smul,
    smul_sub, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]

/-- `G(H) (T^k u) = (G θ^k)(H) u` for `u` supported in `𝖢_m`, `m + k ≤ N`, `𝖢_N ⊆ S`. -/
lemma calc_pow (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {N : ℕ} (hS : ∀ x : Site, Site.norm1 (x - x₀) ≤ N → x ∈ S) (k : ℕ) :
    ∀ (m : ℕ), m + k ≤ N → ∀ (G : ℝ → ℂ), Window j₁ j₂ G → ∀ u : S × Fin M → ℂ, SuppIn x₀ m u →
      Φ G (extendCubeVec ((((δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1)) ^ k) *ᵥ u)) =
        Φ (fun s => G s * (((s - E) / δ : ℝ) : ℂ) ^ k) (extendCubeVec u) := by
  induction k with
  | zero =>
    intro m _ G _ u _
    rw [pow_zero, Matrix.one_mulVec]
    exact congrArg (fun f => Φ f (extendCubeVec u)) (funext fun s => by rw [pow_zero, mul_one])
  | succ k ih =>
    intro m hm G hG u hu
    have hθ : Continuous fun s : ℝ => (((s - E) / δ : ℝ) : ℂ) ^ k := by fun_prop
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih (m + 1) (by omega) G hG _ (suppIn_step hH hu E δ),
      calc_step hAlg hΦ hH (hG.mul_continuous hθ) (fun x hx => hS x (by omega)) hu]
    exact congrArg (fun f => Φ f (extendCubeVec u)) (funext fun s => by rw [pow_succ, mul_assoc])

/-- **`F(H)ψ = ∑_k (F θ^k)(H) w_k`** from the shell expansion of Proposition 19.3 (a), for every window
`F`. -/
lemma calc_expansion (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {l : ℕ} {F : ℝ → ℂ} (hF : Window j₁ j₂ F)
    (w : ℕ → shellBall x₀ (l + 1) × Fin M → ℂ) {ψ : Hil M}
    (hψ : ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (w k)))) :
    Φ F ψ = ∑ k ∈ Finset.range (l + 2), Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ k) (extendCubeVec (w k)) := by
  rw [hψ, ext_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ l + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hsupp : ∀ a : Site × Fin M, extendCubeVec (w k) a ≠ 0 → a.1 ∈ shellBall x₀ (2 * l + 2) := by
    intro a ha
    rw [extendCubeVec_apply] at ha
    split_ifs at ha with h
    · exact mem_shellBall.2 ((mem_shellBall.1 h).trans (by omega))
    · exact absurd rfl ha
  have hu : SuppIn x₀ (l + 1) (restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (w k))) := by
    intro p hp
    change extendCubeVec (w k) (p.1.1, p.2) ≠ 0 at hp
    rw [extendCubeVec_apply] at hp
    split_ifs at hp with h
    · exact mem_shellBall.1 h
    · exact absurd rfl hp
  rw [calc_pow hAlg hΦ hH (N := 2 * l + 2) (fun x hx => mem_shellBall.2 hx) k (l + 1) (by omega) F hF _ hu,
    ext_restrict hsupp]

end QD.Lib.ShellExpansion
