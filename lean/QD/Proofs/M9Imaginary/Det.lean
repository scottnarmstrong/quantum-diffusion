module

public import QD.Defs.M5.Linear
public import QD.Lib.SchurComplement
public import QD.Proofs.M9Imaginary.Algebra
public import QD.Proofs.M9Imaginary.LowRank

/-!
# Lemma 14.7, Step 2: the deterministic decomposition

`H` is the input at time one, `V` the correction, supported on the sites `𝒜`, and
`G̃ = (H - V - z)⁻¹`. On the event where the blocks of `G̃` are bounded, the blocks of `G̃(z₂) - G̃(z₁)` are small and the minors
of order `a` of `G_{𝒜𝒜}(zᵢ)` are small, `[Im G(z₂) - Im G(z₁)]_{QQ}` is a matrix of small norm plus one of rank at most `8a`
(`step_two`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Imaginary

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Ψ = V - V G V` is a matrix of norm at most `ν` plus one of rank at most `a` (proof of Lemma
14.7). -/
lemma psi_split (hE : QD.ExteriorPowerFormula.Stmt) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (B : Finset (Λ × Fin M))
    (hV : ind B * V * ind B = V) {a : ℕ} (ha : 0 < a) {t τ w : ℝ} (ht0 : 0 ≤ t) (hτ : 0 ≤ τ) (hVn : ‖V‖ ≤ w)
    (hmin : ∀ f g : Fin a ↪ B, ‖(G.submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖ ≤ t)
    (ht : (B.card : ℝ) ^ a * t ≤ τ ^ a) :
    ∃ N F : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, V - V * G * V = N + F ∧ F.rank ≤ a ∧ ‖N‖ ≤ w + w ^ 2 * τ := by
  obtain ⟨F, N, h1, hF, hN⟩ := exists_split hE G B ha ht0 hτ hmin ht
  have hPP : ind B * ind B = ind B := (ind_mul_ind_of_subset (Finset.Subset.refl B)).1
  have hPV : ind B * V = V := by
    conv_lhs => rw [← hV]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, hV]
  have hVP : V * ind B = V := by
    conv_lhs => rw [← hV]
    rw [Matrix.mul_assoc _ (ind B) (ind B), hPP, hV]
  have hVGV : V * G * V = V * (F + N) * V := by
    have h2 : V * (ind B * G * ind B) * V = (V * ind B) * G * (ind B * V) := by noncomm_ring
    rw [← h1, h2, hVP, hPV]
  refine ⟨V - V * N * V, (-V) * F * V, ?_, (rank_sandwich_le _ _ _).trans hF, ?_⟩
  · rw [hVGV]
    noncomm_ring
  · have hw : 0 ≤ w := (norm_nonneg _).trans hVn
    have h2 : ‖V * N * V‖ ≤ w * τ * w :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hVn hN (norm_nonneg _) hw)) hVn
        (norm_nonneg _) (mul_nonneg hw hτ))
    refine (norm_sub_le _ _).trans ((add_le_add hVn h2).trans_eq ?_)
    ring

/-- **Step 2 of Lemma 14.7.** -/
lemma step_two (hE : QD.ExteriorPowerFormula.Stmt) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hVH : V.IsHermitian) {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (𝒜 U : Finset Λ)
    (hV : ind (orbOf M 𝒜) * V * ind (orbOf M 𝒜) = V) {a : ℕ} (ha : 0 < a) {t τ w R d : ℝ} (ht0 : 0 ≤ t) (hτ : 0 ≤ τ)
    (hVn : ‖V‖ ≤ w) (hR : 0 ≤ R) (hd : 0 ≤ d) (ht : ((orbOf M 𝒜).card : ℝ) ^ a * t ≤ τ ^ a)
    (hmin₁ : ∀ f g : Fin a ↪ orbOf M 𝒜,
      ‖((matResolvent H z₁).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖ ≤ t)
    (hmin₂ : ∀ f g : Fin a ↪ orbOf M 𝒜,
      ‖((matResolvent H z₂).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖ ≤ t)
    (hR₁ : ∀ x y, ‖block (matResolvent (H - V) z₁) x y‖ ≤ R) (hR₂ : ∀ x y, ‖block (matResolvent (H - V) z₂) x y‖ ≤ R)
    (hdif : ∀ x y, ‖block (matResolvent (H - V) z₂ - matResolvent (H - V) z₁) x y‖ ≤ d)
    (Q : Finset (Fin 3 → ℤ)) (hQU : ∀ x : Λ, x.1 ∈ Q → x ∈ U) (hAU : 𝒜 ⊆ U) :
    ∃ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧ Y₂.rank ≤ 8 * a ∧
      ‖Y₁‖ ≤ U.card * d * (1 + (w + w ^ 2 * τ) * (U.card * R)) ^ 2 ∧
      orbProjSet M Q * (matImPart (matResolvent H z₂) - matImPart (matResolvent H z₁)) * orbProjSet M Q = Y₁ + Y₂ := by
  set QS : Finset Λ := Finset.univ.filter fun x : Λ => x.1 ∈ Q with hQS
  have hPQ : (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ind (orbOf M QS) := by
    rw [orbProjSet, ind]
    refine congrArg _ (funext fun p => ?_)
    simp [mem_orbOf, hQS]
  have hQSU : QS ⊆ U := fun x hx => hQU x (Finset.mem_filter.1 hx).2
  set P := ind (orbOf M 𝒜) with hP
  set PQ := ind (orbOf M QS) with hPQd
  set PU := ind (orbOf M U) with hPU
  have hPQU := ind_mul_ind_of_subset (orbOf_mono (M := M) hQSU)
  have hPAU := ind_mul_ind_of_subset (orbOf_mono (M := M) hAU)
  have hPP : P * P = P := (ind_mul_ind_of_subset (Finset.Subset.refl (orbOf M 𝒜))).1
  have hPV : P * V = V := by
    conv_lhs => rw [← hV]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, hV]
  have hVP : V * P = V := by
    conv_lhs => rw [← hV]
    rw [Matrix.mul_assoc _ P P, hPP, hV]
  -- the resolvent identities at the two parameters
  have key : ∀ z : ℂ, 0 < z.im →
      let G := matResolvent H z
      let Gt := matResolvent (H - V) z
      let Ψ := V - V * G * V
      G = Gt - Gt * Ψ * Gt ∧ (1 + V * Gt) * Ψ = V ∧ Ψ * (1 + Gt * V) = V := by
    intro z hz
    have hA := QD.Lib.SchurComplement.isUnit_sub_smul hH hz
    have hB := QD.Lib.SchurComplement.isUnit_sub_smul (hH.sub hVH) hz
    have e : H - V - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = H - z • 1 - V := sub_right_comm _ _ _
    rw [e] at hB
    have h := inverse_identities hA hB
    rw [← e] at h
    exact psi_identities h.1 h.2
  obtain ⟨hG₁, hl₁, hr₁⟩ := key z₁ hz₁
  obtain ⟨hG₂, hl₂, hr₂⟩ := key z₂ hz₂
  set G₁ := matResolvent H z₁ with hG₁d
  set G₂ := matResolvent H z₂ with hG₂d
  set Gt₁ := matResolvent (H - V) z₁ with hGt₁
  set Gt₂ := matResolvent (H - V) z₂ with hGt₂
  set Ψ₁ := V - V * G₁ * V with hΨ₁
  set Ψ₂ := V - V * G₂ * V with hΨ₂
  have hPΨ : ∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, P * (V - V * G * V) = V - V * G * V ∧
      (V - V * G * V) * P = V - V * G * V := by
    intro G
    constructor
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV]
    · rw [Matrix.sub_mul, Matrix.mul_assoc _ V P, hVP]
  obtain ⟨hPΨ₁, hΨ₁P⟩ : P * Ψ₁ = Ψ₁ ∧ Ψ₁ * P = Ψ₁ := hPΨ G₁
  obtain ⟨hPΨ₂, hΨ₂P⟩ : P * Ψ₂ = Ψ₂ ∧ Ψ₂ * P = Ψ₂ := hPΨ G₂
  have hΔ : Ψ₂ - Ψ₁ = -(Ψ₁ * (P * (Gt₂ - Gt₁) * P) * Ψ₂) := by
    have h := psi_sub hr₁ hl₂
    have e : Ψ₁ * (P * (Gt₂ - Gt₁) * P) * Ψ₂ = Ψ₁ * P * (Gt₂ - Gt₁) * (P * Ψ₂) := by noncomm_ring
    rw [e, hΨ₁P, hPΨ₂, ← h, neg_sub]
  obtain ⟨N₁, F₁, hs₁, hF₁, hN₁⟩ := psi_split hE G₁ V (orbOf M 𝒜) hV ha ht0 hτ hVn hmin₁ ht
  obtain ⟨N₂, F₂, hs₂, hF₂, hN₂⟩ := psi_split hE G₂ V (orbOf M 𝒜) hV ha ht0 hτ hVn hmin₂ ht
  -- the norms
  have hE₁ : ‖PU * Gt₁ * PU‖ ≤ U.card * R := norm_sites_le U _ hR hR₁
  have hE₂ : ‖PU * Gt₂ * PU‖ ≤ U.card * R := norm_sites_le U _ hR hR₂
  have hED : ‖PU * (Gt₂ - Gt₁) * PU‖ ≤ U.card * d := norm_sites_le U _ hd hdif
  have hsand : ∀ (B C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      B * PU = B → PU * C = C → B * (PU * X * PU) * C = B * X * C := by
    intro B C X hB hC
    have e : B * (PU * X * PU) * C = B * PU * X * (PU * C) := by noncomm_ring
    rw [e, hB, hC]
  have hL : ∀ X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, PQ * X * P = PQ * (PU * X * PU) * P := fun X =>
    (hsand PQ P X hPQU.1 hPAU.2).symm
  have hRr : ∀ X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, P * X * PQ = P * (PU * X * PU) * PQ := fun X =>
    (hsand P PQ X hPAU.1 hPQU.2).symm
  have hΔn : ‖P * (Gt₂ - Gt₁) * P‖ ≤ U.card * d := by
    rw [← hsand P P _ hPAU.1 hPAU.2]
    exact (norm_ind_sandwich_le _ _ _).trans hED
  have hD₀n : ‖PQ * (Gt₂ - Gt₁) * PQ‖ ≤ U.card * d := by
    rw [← hsand PQ PQ _ hPQU.1 hPQU.2]
    exact (norm_ind_sandwich_le _ _ _).trans hED
  have hL₁n : ‖PQ * Gt₁ * P‖ ≤ U.card * R := by
    rw [hL]
    exact (norm_ind_sandwich_le _ _ _).trans hE₁
  have hR₂n : ‖P * Gt₂ * PQ‖ ≤ U.card * R := by
    rw [hRr]
    exact (norm_ind_sandwich_le _ _ _).trans hE₂
  have hLd : ‖PQ * Gt₂ * P - PQ * Gt₁ * P‖ ≤ U.card * d := by
    have e : PQ * Gt₂ * P - PQ * Gt₁ * P = PQ * (Gt₂ - Gt₁) * P := by noncomm_ring
    rw [e, hL]
    exact (norm_ind_sandwich_le _ _ _).trans hED
  have hRd : ‖P * Gt₂ * PQ - P * Gt₁ * PQ‖ ≤ U.card * d := by
    have e : P * Gt₂ * PQ - P * Gt₁ * PQ = P * (Gt₂ - Gt₁) * PQ := by noncomm_ring
    rw [e, hRr]
    exact (norm_ind_sandwich_le _ _ _).trans hED
  obtain ⟨D', D'', hD, hD'n, hD''r⟩ := split_bound (L₁ := PQ * Gt₁ * P) (L₂ := PQ * Gt₂ * P)
    (R₁ := P * Gt₁ * PQ) (R₂ := P * Gt₂ * PQ) (D₀ := PQ * (Gt₂ - Gt₁) * PQ) hs₁ hs₂ hΔ hF₁ hF₂ hL₁n hR₂n hLd hRd
    hΔn hD₀n hN₁ hN₂
  have hcomp : ∀ Gt Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, P * Ψ = Ψ → Ψ * P = Ψ →
      PQ * (Gt - Gt * Ψ * Gt) * PQ = PQ * Gt * PQ - (PQ * Gt * P) * Ψ * (P * Gt * PQ) := by
    intro Gt Ψ h1 h2
    have e : (PQ * Gt * P) * Ψ * (P * Gt * PQ) = PQ * Gt * (P * Ψ * P) * Gt * PQ := by noncomm_ring
    rw [e, h1, h2]
    noncomm_ring
  have hmain : PQ * (G₂ - G₁) * PQ = D' + D'' := by
    have h1 := hcomp Gt₁ Ψ₁ hPΨ₁ hΨ₁P
    have h2 := hcomp Gt₂ Ψ₂ hPΨ₂ hΨ₂P
    rw [← hG₁] at h1
    rw [← hG₂] at h2
    have e : ∀ X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, PQ * (X - Y) * PQ = PQ * X * PQ - PQ * Y * PQ :=
      fun X Y => by rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [e, h1, h2, ← hD, e]
    abel
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hr, hn, he⟩ := imPart_split (P := PQ) (ind_conjTranspose _) hmain
  refine ⟨Y₁, Y₂, hY₁, hY₂, ?_, hn.trans hD'n, ?_⟩
  · omega
  · rw [hPQ]
    exact he

end QD.M9Imaginary
