module

public import QD.Lib.M9RemovalWard
public import QD.Lib.M9RemovalProfile
public import QD.Lib.OrbProfileTools

/-!
# Library: Step 2 of removing a correction, the inverse on the support (proof of Lemma 14.17)

With `G̃ = Ã⁻¹`, `G' = (Ã + V)⁻¹` and `Ψ = V - VG'V` ((14.29)):
`G' = G̃ - G̃ΨG̃`, `(1 + VG̃)Ψ = V = Ψ(1 + G̃V)`, and `[P, Ψ] = -Ψ[P, G̃]Ψ` for every `P` commuting with `V`.

The decay of `Ψ`. For `x, y ∈ 𝒜` at distance `d ≥ 2|𝒜|` the paper joins points of `𝒜` at distance at most
`d/(2|𝒜|)` and projects onto the component of `x`. We use instead a radial gap: among the `|𝒜| - 1` radial shells of width
`d/|𝒜|` around `x` below `d` one contains no point of `𝒜`; the points of `𝒜` inside it form a set `U ∋ x`, `y ∉ U`, whose
distance to `𝒜 \ U` exceeds `d/|𝒜| ≥ 2`. So `P_U` commutes with the range-one `V`, and the commutator identity bounds `Ψ_{xy}` by
`‖Ψ‖²` times the blocks of `G̃` between `U` and `𝒜 \ U`, each at most `K̃ |𝒜|^{(q+1)/2} p_J(x,y)` by the scaling of the profile.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9RemovalSupport

open QD.Lib.M9RemovalBlocks

section Algebra

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} {At V : Matrix (σ × Fin M) (σ × Fin M) ℂ}

/-- `G̃ - G' = G'VG̃` and `G̃ - G' = G̃VG'` for `G' = (Ã + V)⁻¹`. -/
lemma inv_sub_inv_add (hAt : IsUnit At) (hA' : IsUnit (At + V)) :
    At⁻¹ - (At + V)⁻¹ = (At + V)⁻¹ * V * At⁻¹ ∧ At⁻¹ - (At + V)⁻¹ = At⁻¹ * V * (At + V)⁻¹ := by
  constructor
  · rw [QD.Lib.M9RemovalWard.inv_sub_inv_eq hA' hAt, add_sub_cancel_left]
  · have h := QD.Lib.M9RemovalWard.inv_sub_inv_eq hAt hA'
    rw [← neg_sub, h, sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- `G' = G̃ - G̃ΨG̃` with `Ψ = V - VG'V` ((14.29)). -/
lemma inv_add_eq (hAt : IsUnit At) (hA' : IsUnit (At + V)) :
    (At + V)⁻¹ = At⁻¹ - At⁻¹ * (V - V * (At + V)⁻¹ * V) * At⁻¹ := by
  obtain ⟨h1, h2⟩ := inv_sub_inv_add hAt hA'
  have e : At⁻¹ * (V - V * (At + V)⁻¹ * V) * At⁻¹ = At⁻¹ * V * At⁻¹ - At⁻¹ * V * ((At + V)⁻¹ * V * At⁻¹) := by
    noncomm_ring
  rw [e, ← h1]
  have e2 : At⁻¹ * V * (At⁻¹ - (At + V)⁻¹) = At⁻¹ * V * At⁻¹ - At⁻¹ * V * (At + V)⁻¹ := by noncomm_ring
  rw [e2, ← h2]
  abel

/-- `(1 + VG̃)Ψ = V`, in the form `VG̃Ψ = V - Ψ`. -/
lemma mul_inv_mul_psi (hAt : IsUnit At) (hA' : IsUnit (At + V)) :
    V * At⁻¹ * (V - V * (At + V)⁻¹ * V) = V - (V - V * (At + V)⁻¹ * V) := by
  obtain ⟨-, h2⟩ := inv_sub_inv_add hAt hA'
  have e : V * At⁻¹ * (V - V * (At + V)⁻¹ * V) = V * At⁻¹ * V - V * (At⁻¹ * V * (At + V)⁻¹) * V := by noncomm_ring
  rw [e, ← h2]
  noncomm_ring

/-- `Ψ(1 + G̃V) = V`, in the form `ΨG̃V = V - Ψ`. -/
lemma psi_mul_inv_mul (hAt : IsUnit At) (hA' : IsUnit (At + V)) :
    (V - V * (At + V)⁻¹ * V) * At⁻¹ * V = V - (V - V * (At + V)⁻¹ * V) := by
  obtain ⟨h1, -⟩ := inv_sub_inv_add hAt hA'
  have e : (V - V * (At + V)⁻¹ * V) * At⁻¹ * V = V * At⁻¹ * V - V * ((At + V)⁻¹ * V * At⁻¹) * V := by noncomm_ring
  rw [e, ← h1]
  noncomm_ring

/-- **The commutator identity** `[P, Ψ] = -Ψ[P, G̃]Ψ` for `P` commuting with `V` (proof of Lemma
14.17). -/
lemma commutator_psi (hAt : IsUnit At) (hA' : IsUnit (At + V)) {P : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    (hPV : P * V = V * P) :
    P * (V - V * (At + V)⁻¹ * V) - (V - V * (At + V)⁻¹ * V) * P =
      -((V - V * (At + V)⁻¹ * V) * (P * At⁻¹ - At⁻¹ * P) * (V - V * (At + V)⁻¹ * V)) := by
  set Ψ := V - V * (At + V)⁻¹ * V with hΨ
  set G := At⁻¹ with hG
  have h1 : V * G * Ψ = V - Ψ := mul_inv_mul_psi hAt hA'
  have h2 : Ψ * G * V = V - Ψ := psi_mul_inv_mul hAt hA'
  have h2' : V - Ψ * G * V = Ψ := by rw [h2]; abel
  have k1 : Ψ * P * G * Ψ = P * V - P * Ψ - (V - Ψ) * P + Ψ * G * P * Ψ := by
    calc Ψ * P * G * Ψ = (V - Ψ * G * V) * P * G * Ψ := by rw [h2']
      _ = V * P * G * Ψ - Ψ * G * (V * P) * G * Ψ := by noncomm_ring
      _ = P * (V * G * Ψ) - Ψ * G * P * (V * G * Ψ) := by rw [← hPV]; noncomm_ring
      _ = P * (V - Ψ) - Ψ * G * P * (V - Ψ) := by rw [h1]
      _ = P * V - P * Ψ - Ψ * G * (P * V) + Ψ * G * P * Ψ := by noncomm_ring
      _ = P * V - P * Ψ - Ψ * G * V * P + Ψ * G * P * Ψ := by rw [hPV]; noncomm_ring
      _ = P * V - P * Ψ - (V - Ψ) * P + Ψ * G * P * Ψ := by rw [h2]
  have e : Ψ * (P * G - G * P) * Ψ = Ψ * P * G * Ψ - Ψ * G * P * Ψ := by noncomm_ring
  rw [e, k1, hPV]
  noncomm_ring

end Algebra

section Lattice

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block of `P_Q Z`. -/
lemma block_proj_mul (Q : Finset (Fin 3 → ℤ)) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (orbProjSet M Q * Z) x y = if x.1 ∈ Q then block Z x y else 0 := by
  ext a b
  by_cases h : x.1 ∈ Q <;> simp [block, orbProjSet, Matrix.diagonal_mul, h]

/-- The block of `Z P_Q`. -/
lemma block_mul_proj (Q : Finset (Fin 3 → ℤ)) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (Z * orbProjSet M Q) x y = if y.1 ∈ Q then block Z x y else 0 := by
  ext a b
  by_cases h : y.1 ∈ Q <;> simp [block, orbProjSet, Matrix.mul_diagonal, h]

/-- `P_U` commutes with `V` when no nonzero block of `V` joins `U` to its complement. -/
lemma proj_comm {U : Finset (Fin 3 → ℤ)} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hV : ∀ x y : Λ, block V x y ≠ 0 → (x.1 ∈ U ↔ y.1 ∈ U)) : orbProjSet M U * V = V * orbProjSet M U := by
  ext p q
  simp only [orbProjSet, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hpq : V p q = 0
  · simp [hpq]
  · have hb : block V p.1 q.1 ≠ 0 := fun h => hpq (by simpa [block] using congrFun (congrFun h p.2) q.2)
    have := hV p.1 q.1 hb
    by_cases hp : p.1.1 ∈ U
    · simp [hp, this.1 hp]
    · have hq : q.1.1 ∉ U := fun hq => hp (this.2 hq)
      simp [hp, hq]

/-- **The radial gap** (replacing the components of the proof of Lemma 14.17). For `x, y ∈ 𝒜` with `2|𝒜| ≤ |x - y|` there
is `U ⊆ 𝒜`
with `x ∈ U`, `y ∉ U` and `|x - y| < |𝒜| |u - v|` for `u ∈ U`, `v ∈ 𝒜 \ U`. -/
lemma exists_radial_gap {A : Finset (Fin 3 → ℤ)} {x y : Fin 3 → ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (hd : 2 * A.card ≤ supDist x y) :
    ∃ U ⊆ A, x ∈ U ∧ y ∉ U ∧ ∀ u ∈ U, ∀ v ∈ A, v ∉ U → supDist x y < A.card * supDist u v := by
  set N := A.card with hN
  set d := supDist x y with hdd
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨x, hx⟩
  have hd0 : 0 < d := by omega
  have hxy : x ≠ y := by
    rintro rfl
    rw [hdd, QD.Lib.Walk.supDist_self] at hd0
    exact lt_irrefl 0 hd0
  set f : (Fin 3 → ℤ) → ℕ := fun a => N * supDist x a / d with hf
  have hfx : f x = 0 := by simp [hf, QD.Lib.Walk.supDist_self]
  have hfy : f y = N := by simp only [hf]; rw [← hdd, Nat.mul_div_cancel _ hd0]
  set S := ((A.erase x).erase y).image f with hS
  have hS2 : S.card < (Icc 1 (N - 1)).card := by
    rw [Nat.card_Icc]
    have h1 : S.card ≤ ((A.erase x).erase y).card := card_image_le
    have h2 : ((A.erase x).erase y).card = N - 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx]
      omega
    have : 2 ≤ N := by
      have := card_le_card (show {x, y} ⊆ A by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)
      rwa [card_pair hxy] at this
    omega
  obtain ⟨k, hk, hkS⟩ := exists_mem_notMem_of_card_lt_card hS2
  rw [mem_Icc] at hk
  have hfk : ∀ a ∈ A, f a ≠ k := by
    intro a ha hak
    by_cases hax : a = x
    · rw [hax, hfx] at hak; omega
    by_cases hay : a = y
    · rw [hay, hfy] at hak; omega
    exact hkS (mem_image.2 ⟨a, mem_erase.2 ⟨hay, mem_erase.2 ⟨hax, ha⟩⟩, hak⟩)
  refine ⟨A.filter fun a => f a < k, filter_subset _ _, mem_filter.2 ⟨hx, by rw [hfx]; omega⟩, ?_, ?_⟩
  · intro h
    have := (mem_filter.1 h).2
    rw [hfy] at this
    omega
  · intro u hu v hv hvU
    have hu' := (mem_filter.1 hu).2
    have hv' : k + 1 ≤ f v := by
      have h1 : ¬ f v < k := fun h => hvU (mem_filter.2 ⟨hv, h⟩)
      have h2 := hfk v hv
      omega
    have e1 : (k + 1) * d ≤ N * supDist x v := (Nat.le_div_iff_mul_le hd0).1 hv'
    have e2 : N * supDist x u < k * d := (Nat.div_lt_iff_lt_mul hd0).1 hu'
    have e3 := QD.Lib.Walk.supDist_triangle x u v
    have e4 : N * supDist x v ≤ N * supDist x u + N * supDist u v := by nlinarith
    nlinarith

/-- A matrix supported on the sites of `𝒜` (in both indices) satisfies `V = P_𝒜 V = V P_𝒜`. -/
lemma proj_mul_of_support {A : Finset (Fin 3 → ℤ)} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A) :
    orbProjSet M A * V = V ∧ V * orbProjSet M A = V := by
  have hz : ∀ p q : Λ × Fin M, V p q ≠ 0 → p.1.1 ∈ A ∧ q.1.1 ∈ A := fun p q h =>
    hVA p.1 q.1 fun hb => h (by simpa [block] using congrFun (congrFun hb p.2) q.2)
  constructor
  · ext p q
    simp only [orbProjSet, Matrix.diagonal_mul]
    by_cases h : V p q = 0
    · simp [h]
    · simp [(hz p q h).1]
  · ext p q
    simp only [orbProjSet, Matrix.mul_diagonal]
    by_cases h : V p q = 0
    · simp [h]
    · simp [(hz p q h).2]

/-- The number of sites of `Λ` in `𝒜` is at most `|𝒜|`. -/
lemma card_filter_mem_le (A : Finset (Fin 3 → ℤ)) : (univ.filter fun u : Λ => u.1 ∈ A).card ≤ A.card :=
  card_le_card_of_injOn Subtype.val (fun _ hu => (mem_filter.1 hu).2) Subtype.val_injective.injOn

/-- A double sum of terms bounded by `c` on `𝒜 × 𝒜` and vanishing elsewhere is at most `|𝒜|² c`. -/
lemma sum_sum_le_card_sq {A : Finset (Fin 3 → ℤ)} {c : ℝ} (hc : 0 ≤ c) (F : Λ → Λ → ℝ)
    (hF : ∀ u v, F u v ≤ if u.1 ∈ A ∧ v.1 ∈ A then c else 0) :
    ∑ u : Λ, ∑ v : Λ, F u v ≤ (A.card : ℝ) ^ 2 * c := by
  have e : ∀ u v : Λ, (if u.1 ∈ A ∧ v.1 ∈ A then c else 0) =
      (if u.1 ∈ A then (1 : ℝ) else 0) * ((if v.1 ∈ A then (1 : ℝ) else 0) * c) := by
    intro u v
    by_cases hu : u.1 ∈ A <;> by_cases hv : v.1 ∈ A <;> simp [hu, hv]
  have h1 : ∑ u : Λ, ∑ v : Λ, F u v ≤ ∑ u : Λ, ∑ v : Λ, if u.1 ∈ A ∧ v.1 ∈ A then c else 0 :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => hF u v
  refine h1.trans ?_
  simp_rw [e, ← mul_sum, ← sum_mul, sum_boole]
  have h2 : ((univ.filter fun u : Λ => u.1 ∈ A).card : ℝ) ≤ A.card := by exact_mod_cast card_filter_mem_le A
  have h0 : (0 : ℝ) ≤ (univ.filter fun u : Λ => u.1 ∈ A).card := Nat.cast_nonneg _
  calc ((univ.filter fun u : Λ => u.1 ∈ A).card : ℝ) * (((univ.filter fun u : Λ => u.1 ∈ A).card : ℝ) * c)
      ≤ (A.card : ℝ) * ((A.card : ℝ) * c) := by gcongr
    _ = (A.card : ℝ) ^ 2 * c := by ring

/-- **The decay of the inverse on the support** (proof of Lemma 14.17): with `G̃ = Ã⁻¹`, `G' = (Ã + V)⁻¹`, `Ψ = V - VG'V`,
`V`
supported on `𝒜` with blocks only at distance at most one, `‖Ψ‖ ≤ ψ` and `‖G̃_{uv}‖ ≤ K p_J(u,v)`:
`‖Ψ_{xy}‖ ≤ (ψ(1 + 2|𝒜|)^{(q+1)/2} + ψ²|𝒜|² K |𝒜|^{(q+1)/2}) p_J(x,y)`. -/
theorem psi_decay {At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {Cpr q J K ψ : ℝ}
    (hAt : IsUnit At) (hA' : IsUnit (At + V)) (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A)
    (hVr : ∀ x y : Λ, block V x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hq : 0 ≤ q) (hL : 1 ≤ Cpr * q * J) (hK : 0 ≤ K)
    (hGt : ∀ u v : Λ, ‖block At⁻¹ u v‖ ≤ K * profile Cpr q J u.1 v.1)
    (hψ : ‖V - V * (At + V)⁻¹ * V‖ ≤ ψ) (x y : Λ) :
    ‖block (V - V * (At + V)⁻¹ * V) x y‖ ≤
      (ψ * (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) +
        ψ ^ 2 * ((A.card : ℝ) ^ 2 * (K * (A.card : ℝ) ^ ((q + 1) / 2)))) * profile Cpr q J x.1 y.1 := by
  set Ψ := V - V * (At + V)⁻¹ * V with hΨdef
  set N : ℝ := (A.card : ℝ) with hN
  set e : ℝ := (q + 1) / 2 with he
  have hL0 : 0 < Cpr * q * J := one_pos.trans_le hL
  have hp : ∀ u v : Fin 3 → ℤ, 0 < profile Cpr q J u v := QD.Lib.M9RemovalProfile.profile_pos hL0
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  obtain ⟨hPV1, hPV2⟩ := proj_mul_of_support (M := M) hVA
  have hPΨ : orbProjSet M A * Ψ = Ψ := by
    rw [hΨdef, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV1]
  have hΨP : Ψ * orbProjSet M A = Ψ := by
    rw [hΨdef, Matrix.sub_mul, Matrix.mul_assoc, hPV2]
  have hNe : 0 ≤ N ^ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsecond : 0 ≤ ψ ^ 2 * (N ^ 2 * (K * N ^ e)) := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hK hNe))
  have hc0 : 0 ≤ K * N ^ e * profile Cpr q J x.1 y.1 := mul_nonneg (mul_nonneg hK hNe) (hp _ _).le
  have h1e : 0 ≤ (1 + 2 * N) ^ e := Real.rpow_nonneg (by positivity) _
  by_cases hxA : x.1 ∈ A
  swap
  · rw [← hPΨ, block_proj_mul]
    simp only [hxA, ↓reduceIte, norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hψ0 h1e) hsecond) (hp _ _).le
  by_cases hyA : y.1 ∈ A
  swap
  · rw [← hΨP, block_mul_proj]
    simp only [hyA, ↓reduceIte, norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hψ0 h1e) hsecond) (hp _ _).le
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Finset.card_pos.2 ⟨x.1, hxA⟩
  by_cases hd : supDist x.1 y.1 < 2 * A.card
  · -- short distances: `‖Ψ‖` directly
    have h1 := QD.Lib.M9RemovalProfile.rpow_le_profile hq hL x.1 y.1
    have h2 : (1 + (supDist x.1 y.1 : ℝ)) ^ (-e) ≥ (1 + 2 * N) ^ (-e) := by
      have hd' : (supDist x.1 y.1 : ℝ) ≤ 2 * N := by
        rw [hN]; exact_mod_cast hd.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by rw [he]; linarith)
    have h3 : 1 ≤ (1 + 2 * N) ^ e * profile Cpr q J x.1 y.1 := by
      have h4 : (1 + 2 * N) ^ e * (1 + 2 * N) ^ (-e) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (1 + 2 * N) ^ e * (1 + 2 * N) ^ (-e) := h4.symm
        _ ≤ (1 + 2 * N) ^ e * profile Cpr q J x.1 y.1 := mul_le_mul_of_nonneg_left (h2.trans h1) h1e
    calc ‖block Ψ x y‖ ≤ ψ := (QD.Lib.norm_block_le _ _ _).trans hψ
      _ ≤ ψ * ((1 + 2 * N) ^ e * profile Cpr q J x.1 y.1) := le_mul_of_one_le_right hψ0 h3
      _ ≤ (ψ * (1 + 2 * N) ^ e + ψ ^ 2 * (N ^ 2 * (K * N ^ e))) * profile Cpr q J x.1 y.1 := by
        nlinarith [mul_nonneg hsecond (hp x.1 y.1).le]
  push Not at hd
  obtain ⟨U, hUA, hxU, hyU, hsep⟩ := exists_radial_gap hxA hyA hd
  have hcomm : orbProjSet M U * V = V * orbProjSet M U := by
    refine proj_comm fun u v huv => ?_
    obtain ⟨huA, hvA⟩ := hVA u v huv
    have h1 := hVr u v huv
    constructor
    · intro hu
      by_contra hv
      have := hsep u.1 hu v.1 hvA hv
      nlinarith
    · intro hv
      by_contra hu
      have := hsep v.1 hv u.1 huA hu
      rw [QD.Lib.SupDist.supDist_comm v.1 u.1] at this
      nlinarith
  have hc := commutator_psi hAt hA' hcomm
  rw [← hΨdef] at hc
  set X := orbProjSet M U * At⁻¹ - At⁻¹ * orbProjSet M U with hX
  have hblk : block Ψ x y = -block (Ψ * X * Ψ) x y := by
    have h1 := congrArg (fun Z => block Z x y) hc
    simp only [block_sub, block_proj_mul, block_mul_proj, hxU, hyU, ↓reduceIte, sub_zero] at h1
    rw [h1]
    ext a b
    rfl
  have hXΨ : Ψ * X * Ψ = Ψ * (orbProjSet M A * X * orbProjSet M A) * Ψ := by
    calc Ψ * X * Ψ = Ψ * orbProjSet M A * X * (orbProjSet M A * Ψ) := by rw [hΨP, hPΨ]
      _ = Ψ * (orbProjSet M A * X * orbProjSet M A) * Ψ := by simp only [Matrix.mul_assoc]
  have hscale : ∀ u v : Λ, ‖block (orbProjSet M A * X * orbProjSet M A) u v‖ ≤
      if u.1 ∈ A ∧ v.1 ∈ A then K * N ^ e * profile Cpr q J x.1 y.1 else 0 := by
    intro u v
    rw [block_mul_proj, block_proj_mul]
    by_cases hu : u.1 ∈ A
    swap
    · simp [hu]
    by_cases hv : v.1 ∈ A
    swap
    · simp [hv]
    simp only [hu, hv, and_self, ↓reduceIte]
    rw [hX, block_sub, block_proj_mul, block_mul_proj]
    have hbound : ∀ a b : Fin 3 → ℤ, a ∈ U → b ∈ A → b ∉ U →
        profile Cpr q J a b ≤ N ^ e * profile Cpr q J x.1 y.1 := by
      intro a b ha hb hbU
      have := hsep a ha b hb hbU
      have h' : (supDist x.1 y.1 : ℝ) ≤ N * supDist a b := by
        rw [hN]; exact_mod_cast this.le
      exact QD.Lib.M9RemovalProfile.profile_le_scale hN1 hq hL0 h'
    by_cases huU : u.1 ∈ U <;> by_cases hvU : v.1 ∈ U
    · simp only [huU, hvU, ↓reduceIte, sub_self, norm_zero]
      exact hc0
    · simp only [huU, hvU, ↓reduceIte, sub_zero]
      calc ‖block At⁻¹ u v‖ ≤ K * profile Cpr q J u.1 v.1 := hGt u v
        _ ≤ K * (N ^ e * profile Cpr q J x.1 y.1) := mul_le_mul_of_nonneg_left (hbound _ _ huU hv hvU) hK
        _ = K * N ^ e * profile Cpr q J x.1 y.1 := by ring
    · simp only [huU, hvU, ↓reduceIte, zero_sub, norm_neg]
      calc ‖block At⁻¹ u v‖ ≤ K * profile Cpr q J u.1 v.1 := hGt u v
        _ = K * profile Cpr q J v.1 u.1 := by rw [QD.Lib.M9RemovalProfile.profile_symm]
        _ ≤ K * (N ^ e * profile Cpr q J x.1 y.1) := mul_le_mul_of_nonneg_left (hbound _ _ hvU hu huU) hK
        _ = K * N ^ e * profile Cpr q J x.1 y.1 := by ring
    · simp only [huU, hvU, ↓reduceIte, sub_self, norm_zero]
      exact hc0
  have hW : ‖orbProjSet M A * X * orbProjSet M A‖ ≤ N ^ 2 * (K * N ^ e * profile Cpr q J x.1 y.1) :=
    (norm_le_sum_blocks _).trans (sum_sum_le_card_sq hc0 _ hscale)
  rw [hblk, norm_neg, hXΨ]
  calc ‖block (Ψ * (orbProjSet M A * X * orbProjSet M A) * Ψ) x y‖
      ≤ ‖Ψ * (orbProjSet M A * X * orbProjSet M A) * Ψ‖ := QD.Lib.norm_block_le _ _ _
    _ ≤ ψ * (N ^ 2 * (K * N ^ e * profile Cpr q J x.1 y.1)) * ψ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hψ hW (norm_nonneg _) hψ0)) hψ
          (norm_nonneg _) (mul_nonneg hψ0 (mul_nonneg (sq_nonneg _) hc0))
    _ ≤ (ψ * (1 + 2 * N) ^ e + ψ ^ 2 * (N ^ 2 * (K * N ^ e))) * profile Cpr q J x.1 y.1 := by
        have h0 : 0 ≤ ψ * (1 + 2 * N) ^ e * profile Cpr q J x.1 y.1 :=
          mul_nonneg (mul_nonneg hψ0 h1e) (hp _ _).le
        nlinarith

end Lattice

end QD.Lib.M9RemovalSupport
