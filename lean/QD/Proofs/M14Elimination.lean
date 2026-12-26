module

public import QD.Statements.M14.M14Elimination
public import QD.Statements.M14.M14Exterior
public import QD.Statements.M14.M14Hopping
public import QD.Statements.M9.Levelcount
public import QD.Proofs.M14Elimination.Ball
public import QD.Lib.DirectionsCore
public import QD.Lib.ImaginaryTools

/-!
# Proof of Lemma 19.8 

The statement is deterministic: the three inputs of the statement are not used. The inverse bound is
`QD.M14Elimination.ball_lower`
(the descent (19.7)). For the second bound, `u = G⁰ ℛ w`; the exterior equation
gives `u` outside the ball through
`G^e`, the ball equation gives `A(z_*) u = P^*(i - Σ)(w - u_l)` with `Σ = 𝒲_l^* G^e 𝒲_l`, and the Ward identity
is applied on
the whole cube and then on its exterior part.
-/

@[expose] public section

open Complex QD.Lib.L1Shells
open scoped Matrix ComplexOrder

namespace QD.M14Elimination

/-! ### Quadratic forms -/

section Forms

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A form of a vector supported on the range of `e` is the form of the submatrix. -/
lemma form_submatrix {e : α → β} (he : Function.Injective e) (B : Matrix β β ℂ) (g : β → ℂ)
    (hg : ∀ b ∉ Set.range e, g b = 0) :
    star g ⬝ᵥ (B *ᵥ g) = star (g ∘ e) ⬝ᵥ (B.submatrix e e *ᵥ (g ∘ e)) := by
  have hin : ∀ i, (B *ᵥ g) (e i) = (B.submatrix e e *ᵥ (g ∘ e)) i := fun i =>
    (Fintype.sum_of_injective e he _ _ (fun b hb => by rw [hg b hb, mul_zero]) fun _ => rfl).symm
  refine (Fintype.sum_of_injective e he _ _ (fun b hb => ?_) fun i => ?_).symm
  · rw [Pi.star_apply, hg b hb, star_zero, zero_mul]
  · rw [← hin]
    rfl

lemma form_conj (R : Matrix α β ℂ) (T : Matrix α α ℂ) (x : β → ℂ) :
    star x ⬝ᵥ ((Rᴴ * T * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (T *ᵥ (R *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- The Ward identity: `⟨f, Im (H - z)⁻¹ f⟩ = (Im z) ‖(H - z)⁻¹ f‖²`. -/
lemma form_resolvent [DecidableEq β] {H : Matrix β β ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (f : β → ℂ) :
    star f ⬝ᵥ (matImPart (matResolvent H z) *ᵥ f) = ((z.im * vecNorm2 (matResolvent H z *ᵥ f) ^ 2 : ℝ) : ℂ) := by
  have h : matImPart (matResolvent H z) = (z.im : ℂ) • ((matResolvent H z)ᴴ * matResolvent H z) :=
    (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
  rw [h, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, star_dotProduct_self, smul_eq_mul, ofReal_mul]

lemma sub_smul_mulVec_resolvent [DecidableEq β] {H : Matrix β β ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (f : β → ℂ) : (H - z • (1 : Matrix β β ℂ)) *ᵥ (matResolvent H z *ᵥ f) = f := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  rw [matResolvent, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

lemma resolvent_mulVec_of_eq [DecidableEq β] {H : Matrix β β ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {y f : β → ℂ} (h : (H - z • (1 : Matrix β β ℂ)) *ᵥ y = f) : y = matResolvent H z *ᵥ f := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  rw [matResolvent, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

end Forms

variable {M : ℕ}

/-! ### The second bound -/

/-- The quadratic form of `Im G⁰` on `ℛ w` is at least `J^{-(8l+16)ν₅} ‖w‖²` (proof of Lemma 19.8), with
`P = J^{ν₅}` and
`Q = J^{ν_e}`. -/
lemma imaginary_lower {l : ℕ} {x₀ : Site} {Λ' : Finset Site} (hΛ : shellBall x₀ (l + 1) ⊆ Λ')
    {H' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} (hH' : H'.IsHermitian)
    (hrange : ∀ a b : Λ' × Fin M, 1 < Site.norm1 (a.1.1 - b.1.1) → H' a b = 0)
    {z : ℂ} (hz : 0 < z.im) (hz4 : ‖z‖ ≤ 4) {P Q : ℝ} (hQ : 1 ≤ Q) (hQP : Q ≤ P)
    (hP : ((l : ℝ) + 1) * 13 ^ (2 * l) + 3 ≤ P)
    (𝓑 : Finset (Λ' × Fin M)) (h𝓑 : ∀ a : Λ' × Fin M, a ∈ 𝓑 ↔ a.1.1 ∈ shellBall x₀ l)
    (E : Matrix (shellSet x₀ (l + 1) × Fin M) (shellSet x₀ (l + 1) × Fin M) ℂ)
    (hE : ∀ (a b : shellSet x₀ (l + 1) × Fin M) (a' b' : (𝓑ᶜ : Finset (Λ' × Fin M))),
      a'.1.1.1 = a.1.1 → a'.1.2 = a.2 → b'.1.1.1 = b.1.1 → b'.1.2 = b.2 → E a b = deletedResolvent H' z 𝓑 a' b')
    (hEnorm : matOpNorm E ≤ Q ^ 3)
    (hW : ∀ k ≤ l, P⁻¹ ≤ leastSingularValue (hoppingBlock H' x₀ k))
    (hPSD : ((hoppingBlock H' x₀ l)ᴴ * matImPart E * hoppingBlock H' x₀ l - (((P ^ 2)⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hC : matOpNorm (matCompress (cubeToMat H') (shellBall x₀ l) (shellBall x₀ l)) ≤ Q)
    (hWn : ∀ k ≤ l, ∀ u : shellSet x₀ k × Fin M → ℂ, vecNorm2 (hoppingBlock H' x₀ k *ᵥ u) ≤ Q * vecNorm2 u)
    (w : shellSet x₀ l × Fin M → ℂ) :
    (P ^ (8 * l + 16))⁻¹ * vecNorm2 w ^ 2 ≤
      z.im * vecNorm2 (matResolvent H' z *ᵥ fun a : Λ' × Fin M =>
        if a.1.1 ∈ shellSet x₀ l then I * zext (shellSet x₀ l) w (a.1.1, a.2)
        else if a.1.1 ∈ shellSet x₀ (l + 1) then app (cubeToMat H') (shellSet x₀ l) (zext (shellSet x₀ l) w)
            (a.1.1, a.2)
        else 0) ^ 2 := by
  set K := cubeToMat H' with hK
  set wf := zext (shellSet x₀ l) w with hwf
  set F : Site × Fin M → ℂ := fun a => if a.1 ∈ shellSet x₀ l then I * wf a
      else if a.1 ∈ shellSet x₀ (l + 1) then app K (shellSet x₀ l) wf a else 0 with hF
  set FΛ : Λ' × Fin M → ℂ := fun a => F (a.1.1, a.2) with hFΛ
  change _ ≤ z.im * vecNorm2 (matResolvent H' z *ᵥ FΛ) ^ 2
  set U := matResolvent H' z *ᵥ FΛ with hU
  have hP1 : 1 ≤ P := hQ.trans hQP
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  -- the entries of `K`
  have hKin : ∀ a b : Λ' × Fin M, K (a.1.1, a.2) (b.1.1, b.2) = H' a b := by
    intro a b
    rw [hK, cubeToMat, dite_eq_left a.1.2, dite_eq_left b.1.2]
  have hKherm : ∀ a b, star (K a b) = K b a := by
    intro a b
    rw [hK]
    unfold cubeToMat
    by_cases ha : a.1 ∈ Λ'
    · by_cases hb : b.1 ∈ Λ'
      · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha]
        exact hH'.apply _ _
      · rw [dite_eq_left ha, dite_eq_right hb, dite_eq_right hb, star_zero]
    · rw [dite_eq_right ha, star_zero]
      by_cases hb : b.1 ∈ Λ'
      · rw [dite_eq_left hb, dite_eq_right ha]
      · rw [dite_eq_right hb]
  have hKrange : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0 := by
    intro a b h
    rw [hK]
    unfold cubeToMat
    split_ifs
    · exact hrange _ _ h
    · rfl
    · rfl
  -- the sites
  have hCΛ : (shellBall x₀ l) ⊆ Λ' := fun x hx => hΛ (mem_shellBall.2 (by
    have := mem_shellBall.1 hx
    omega))
  have hTΛ : (shellSet x₀ (l + 1)) ⊆ Λ' := fun x hx => hΛ (mem_shellBall.2 (mem_shellSet.1 hx).le)
  have hSC : (shellSet x₀ l) ⊆ shellBall x₀ l := fun x hx => mem_shellBall.2 (mem_shellSet.1 hx).le
  have hTC : ∀ x ∈ shellSet x₀ (l + 1), x ∉ shellBall x₀ l := fun x hx c => by
    have h1 := mem_shellSet.1 hx
    have h2 := mem_shellBall.1 c
    omega
  have hST : ∀ x ∈ shellSet x₀ l, x ∉ shellSet x₀ (l + 1) := fun x hx hx' => hTC x hx' (hSC hx)
  -- the equation on the cube
  set Uf := zext Λ' U with hUf
  have hUfΛ : ∀ a : Λ' × Fin M, Uf (a.1.1, a.2) = U a := fun a => congrFun (res_zext Λ' U) a
  have happ : ∀ (f : Site × Fin M → ℂ) (a : Λ' × Fin M),
      app K Λ' f (a.1.1, a.2) = (H' *ᵥ fun b : Λ' × Fin M => f (b.1.1, b.2)) a := by
    intro f a
    refine ((sum_orbitals Λ' fun b => K (a.1.1, a.2) b * f b).symm).trans ?_
    exact Finset.sum_congr rfl fun b _ => by rw [hKin]
  have heq : ∀ a : Λ' × Fin M, app K Λ' Uf (a.1.1, a.2) - z * U a = FΛ a := by
    intro a
    have h := congrFun (sub_smul_mulVec_resolvent hH' hz FΛ) a
    rw [← hU, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [happ]
    simp only [hUfΛ]
    exact h
  -- entries from the ball to its complement
  have hfar : ∀ (a b : Site × Fin M), a.1 ∈ shellBall x₀ l → b.1 ∉ shellBall x₀ l →
      b.1 ∉ shellSet x₀ (l + 1) ∨ a.1 ∉ shellSet x₀ l →
      K a b = 0 := by
    intro a b ha hb h
    refine entry_eq_zero hKrange x₀ (Or.inl ?_)
    have h1 := mem_shellBall.1 ha
    have h2 : ¬ Site.norm1 (b.1 - x₀) ≤ l := fun c => hb (mem_shellBall.2 c)
    rcases h with h | h
    · have h3 : Site.norm1 (b.1 - x₀) ≠ (l + 1 : ℕ) := fun c => h (mem_shellSet.2 c)
      omega
    · have h3 : Site.norm1 (a.1 - x₀) ≠ l := fun c => h (mem_shellSet.2 c)
      omega
  have hfar' : ∀ (a b : Site × Fin M), a.1 ∉ shellBall x₀ l → b.1 ∈ shellBall x₀ l →
      a.1 ∉ shellSet x₀ (l + 1) ∨ b.1 ∉ shellSet x₀ l →
      K a b = 0 := by
    intro a b ha hb h
    rw [← hKherm, hfar b a hb ha h, star_zero]
  set d := res (shellSet x₀ l) (fun a => wf a - Uf a) with hd
  set W := hoppingBlock H' x₀ l with hWdef
  have hWK : W = matCompress K (shellSet x₀ (l + 1)) (shellSet x₀ l) := rfl
  set h := W *ᵥ d with hh
  set g : Site × Fin M → ℂ := fun a => if a.1 ∈ shellSet x₀ (l + 1) then app K (shellSet x₀ l) (fun b => wf b - Uf b) a
      else 0 with hg
  have hgT : res (shellSet x₀ (l + 1)) g = h := by
    rw [hh, hWK, hd, matCompress_mulVec]
    funext a
    exact ite_eq_left a.1.2
  -- the exterior equation
  have hmemc : ∀ a : Λ' × Fin M, a ∈ 𝓑ᶜ ↔ a.1.1 ∉ shellBall x₀ l := fun a => by rw [Finset.mem_compl, h𝓑]
  set y : (𝓑ᶜ : Finset (Λ' × Fin M)) → ℂ := fun a => U a.1 with hy
  set g' : (𝓑ᶜ : Finset (Λ' × Fin M)) → ℂ := fun a => g (a.1.1.1, a.1.2) with hg'
  have hD : (compress H' 𝓑ᶜ).IsHermitian := hH'.submatrix _
  have hext : (compress H' 𝓑ᶜ - z • (1 : Matrix (𝓑ᶜ : Finset (Λ' × Fin M)) (𝓑ᶜ : Finset (Λ' × Fin M)) ℂ)) *ᵥ y
      = g' := by
    funext a
    have haC : a.1.1.1 ∉ shellBall x₀ l := (hmemc _).1 a.2
    set Uo : Site × Fin M → ℂ := fun b => if b.1 ∈ shellBall x₀ l then 0 else Uf b with hUo
    have h1 : (compress H' 𝓑ᶜ *ᵥ y) a = app K Λ' Uo (a.1.1.1, a.1.2) := by
      rw [happ]
      have h2 : ∑ b : Λ' × Fin M, H' a.1 b * Uo (b.1.1, b.2) =
          ∑ b ∈ 𝓑ᶜ, H' a.1 b * Uo (b.1.1, b.2) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
        have hbC : b.1.1 ∈ shellBall x₀ l := by
          by_contra c
          exact hb ((hmemc b).2 c)
        rw [hUo]
        simp only [ite_eq_left hbC, mul_zero]
      refine Eq.trans ?_ h2.symm
      rw [← Finset.sum_coe_sort 𝓑ᶜ fun b => H' a.1 b * Uo (b.1.1, b.2)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbC : b.1.1.1 ∉ shellBall x₀ l := (hmemc _).1 b.2
      rw [hUo]
      simp only [ite_eq_right hbC, hUfΛ]
      rfl
    have h3 : app K Λ' Uf (a.1.1.1, a.1.2) =
        app K Λ' Uo (a.1.1.1, a.1.2) + app K (shellBall x₀ l) Uf (a.1.1.1, a.1.2) := by
      unfold app
      have h4 : ∑ x ∈ shellBall x₀ l, ∑ o : Fin M, K (a.1.1.1, a.1.2) (x, o) * Uf (x, o) =
          ∑ x ∈ Λ', ∑ o : Fin M, K (a.1.1.1, a.1.2) (x, o) * (if x ∈ shellBall x₀ l then Uf (x, o) else 0) := by
        refine (Finset.sum_congr rfl fun x hx => ?_).trans (Finset.sum_subset hCΛ fun x _ hx => ?_)
        · simp only [ite_eq_left hx]
        · simp only [ite_eq_right hx, mul_zero, Finset.sum_const_zero]
      rw [h4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [hUo]
      split_ifs <;> ring
    have h5 : app K (shellBall x₀ l) Uf (a.1.1.1, a.1.2) =
        if a.1.1.1 ∈ shellSet x₀ (l + 1) then app K (shellSet x₀ l) Uf (a.1.1.1, a.1.2) else 0 := by
      split_ifs with haT
      · refine (Finset.sum_subset hSC fun x hx hxS => Finset.sum_eq_zero fun o _ => ?_).symm
        rw [hfar' _ (x, o) haC hx (Or.inr hxS), zero_mul]
      · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun o _ => ?_
        rw [hfar' _ (x, o) haC hx (Or.inl haT), zero_mul]
    have haS : a.1.1.1 ∉ shellSet x₀ l := fun c => haC (hSC c)
    have h6 : FΛ a.1 = if a.1.1.1 ∈ shellSet x₀ (l + 1) then app K (shellSet x₀ l) wf (a.1.1.1, a.1.2) else 0 := by
      simp only [hFΛ, hF, ite_eq_right haS]
    have h7 : app K (shellSet x₀ l) (fun b => wf b - Uf b) (a.1.1.1, a.1.2) =
        app K (shellSet x₀ l) wf (a.1.1.1, a.1.2) - app K (shellSet x₀ l) Uf (a.1.1.1, a.1.2) := by
      unfold app
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h8 := heq a.1
    rw [h3, h5, h6] at h8
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1]
    simp only [hy, hg', hg, h7]
    split_ifs at h8 ⊢ <;> linear_combination h8
  have hyR : y = matResolvent (compress H' 𝓑ᶜ) z *ᵥ g' := resolvent_mulVec_of_eq hD hz hext
  -- the outer shell inside the exterior
  have hTc : ∀ a : (shellSet x₀ (l + 1)) × Fin M, (⟨⟨a.1.1, hTΛ a.1.2⟩, a.2⟩ : Λ' × Fin M) ∈ 𝓑ᶜ :=
      fun a => (hmemc _).2 (hTC _ a.1.2)
  set e : (shellSet x₀ (l + 1)) × Fin M → (𝓑ᶜ : Finset (Λ' × Fin M)) := fun a => ⟨_, hTc a⟩ with he
  have heinj : Function.Injective e := by
    intro a b hab
    have h1 : (e a).1 = (e b).1 := congrArg Subtype.val hab
    have h2 := Prod.ext_iff.1 h1
    exact Prod.ext (Subtype.ext (congrArg (fun x : Λ' => x.1) h2.1)) h2.2
  have hg'e : g' ∘ e = h := by
    rw [← hgT]
    rfl
  have hg'0 : ∀ a ∉ Set.range e, g' a = 0 := by
    intro a ha
    have haT : a.1.1.1 ∉ shellSet x₀ (l + 1) := fun c => ha ⟨(⟨a.1.1.1, c⟩, a.1.2), rfl⟩
    simp only [hg', hg, ite_eq_right haT]
  have hEsub : (deletedResolvent H' z 𝓑).submatrix e e = E := by
    ext a b
    exact (hE a b (e a) (e b) rfl rfl rfl rfl).symm
  -- `u` on the outer shell
  have hUT : res (shellSet x₀ (l + 1)) Uf = E *ᵥ h := by
    funext a
    have h1 : res (shellSet x₀ (l + 1)) Uf a = y (e a) := hUfΛ (e a).1
    rw [h1, hyR, ← hEsub, ← hg'e]
    refine (Fintype.sum_of_injective e heinj _ _ (fun b hb => ?_) fun _ => rfl).symm
    rw [hg'0 b hb, mul_zero]
  -- the ball equation
  set V := Wᴴ *ᵥ (E *ᵥ h) with hV
  have hVapp : ∀ a : Site × Fin M, a.1 ∈ shellBall x₀ l →
      app K (shellSet x₀ (l + 1)) Uf a = if hS : a.1 ∈ shellSet x₀ l then V (⟨a.1, hS⟩, a.2) else 0 := by
    intro a haC
    split_ifs with haS
    · rw [hV, ← hUT, hWK]
      refine (sum_orbitals (shellSet x₀ (l + 1)) fun b => K a b * Uf b).symm.trans
          (Finset.sum_congr rfl fun b _ => ?_)
      change K a (b.1.1, b.2) * Uf (b.1.1, b.2) = star (K (b.1.1, b.2) (a.1, a.2)) * Uf (b.1.1, b.2)
      rw [hKherm]
    · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun o _ => ?_
      rw [hfar a (x, o) haC (hTC x hx) (Or.inr haS), zero_mul]
  have hball : ballMatrix K x₀ l z *ᵥ res (shellBall x₀ l) Uf =
      res (shellBall x₀ l) (zext (shellSet x₀ l) (I • d - V)) := by
    rw [ballMatrix_mulVec]
    funext a
    set b : Site × Fin M := (a.1.1, a.2) with hb
    have haC : b.1 ∈ shellBall x₀ l := a.1.2
    have haΛ : b.1 ∈ Λ' := hCΛ haC
    have h1 := heq (⟨b.1, haΛ⟩, b.2)
    rw [← hUfΛ] at h1
    have h2 : app K Λ' Uf b = app K (shellBall x₀ l) Uf b + app K (shellSet x₀ (l + 1)) Uf b := by
      unfold app
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx hx' => hTC x hx' hx)]
      refine (Finset.sum_subset (Finset.union_subset hCΛ hTΛ) fun x _ hx => Finset.sum_eq_zero fun o _ => ?_).symm
      rw [Finset.mem_union, not_or] at hx
      dsimp only
      rw [hfar b (x, o) haC hx.1 (Or.inl hx.2), zero_mul]
    have h3 : FΛ (⟨b.1, haΛ⟩, b.2) = if b.1 ∈ shellSet x₀ l then I * wf b else 0 := by
      have haT : b.1 ∉ shellSet x₀ (l + 1) := fun c => hTC _ c haC
      simp only [hFΛ, hF, ite_eq_right haT]
    change app K Λ' Uf b - z * Uf b = _ at h1
    rw [h2, h3, hVapp b haC] at h1
    change app K (shellBall x₀ l) Uf b - z * Uf b - I * (if b.1 ∈ shellSet x₀ l then Uf b else 0) =
        zext (shellSet x₀ l) (I • d - V) b
    unfold zext
    split_ifs at h1 ⊢ with haS
    · have h4 : d (⟨b.1, haS⟩, b.2) = wf b - Uf b := rfl
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4]
      linear_combination h1
    · linear_combination h1
  -- the norm of `A(z) u`
  have hAu : vecNorm2 (ballMatrix K x₀ l z *ᵥ res (shellBall x₀ l) Uf) ≤ (1 + Q ^ 5) * vecNorm2 d := by
    have h1 : vecNorm2 (res (shellBall x₀ l) (zext (shellSet x₀ l) (I • d - V))) = vecNorm2 (I • d - V) := by
      refine (sq_eq_sq₀ (vecNorm2_nonneg _) (vecNorm2_nonneg _)).1 ?_
      change nrm (shellBall x₀ l) (zext (shellSet x₀ l) (I • d - V)) ^ 2 = _
      conv_rhs => rw [← res_zext (shellSet x₀ l) (I • d - V)]
      change _ = nrm (shellSet x₀ l) (zext (shellSet x₀ l) (I • d - V)) ^ 2
      rw [nrm_sq, nrm_sq]
      refine (Finset.sum_subset hSC fun x _ hx => Finset.sum_eq_zero fun o _ => ?_).symm
      rw [zext, dite_eq_right hx, norm_zero, zero_pow two_ne_zero]
    have h2 : vecNorm2 h ≤ Q * vecNorm2 d := hWn l le_rfl d
    have h3 : vecNorm2 (E *ᵥ h) ≤ Q ^ 3 * (Q * vecNorm2 d) :=
      (vecNorm2_mulVec_le _ _).trans (mul_le_mul hEnorm h2 (vecNorm2_nonneg _) (pow_nonneg hQ0 _))
    have h4 : vecNorm2 V ≤ Q * (Q ^ 3 * (Q * vecNorm2 d)) :=
      (vecNorm2_conjTranspose_le W hQ0 (hWn l le_rfl) _).trans (mul_le_mul_of_nonneg_left h3 hQ0)
    rw [hball, h1]
    refine (vecNorm2_sub_le _ _).trans ?_
    rw [vecNorm2_smul, norm_I, one_mul]
    have e5 : (1 + Q ^ 5) * vecNorm2 d = vecNorm2 d + Q * (Q ^ 3 * (Q * vecNorm2 d)) := by ring
    linarith
  -- `‖w‖ ≤ P^{4l+7} ‖w - u_l‖`
  have hinv : vecNorm2 (res (shellBall x₀ l) Uf) ≤ P ^ (4 * l + 1) *
      vecNorm2 (ballMatrix K x₀ l z *ᵥ res (shellBall x₀ l) Uf) := by
    refine ball_lower hKherm hKrange x₀ l hz.le hz4 hQ hQP (by linarith) (fun k hk => ?_) hC _
    exact hW k hk.le
  have hwd : vecNorm2 w ≤ P ^ (4 * l + 7) * vecNorm2 d := by
    have h1 : w = d + res (shellSet x₀ l) Uf := by
      funext a
      have h2 : wf (a.1.1, a.2) = w a := congrFun (res_zext (shellSet x₀ l) w) a
      change w a = (wf (a.1.1, a.2) - Uf (a.1.1, a.2)) + Uf (a.1.1, a.2)
      rw [sub_add_cancel, h2]
    have h2 : vecNorm2 (res (shellSet x₀ l) Uf) ≤ P ^ (4 * l + 1) * ((1 + P ^ 5) * vecNorm2 d) := by
      refine (nrm_mono hSC Uf).trans (hinv.trans (mul_le_mul_of_nonneg_left (hAu.trans ?_) (pow_nonneg hP0.le _)))
      exact mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_left₀ hQ0 hQP 5) 1) (vecNorm2_nonneg _)
    have h3 : 1 + P ^ (4 * l + 1) * (1 + P ^ 5) ≤ P ^ (4 * l + 7) := by
      have hP3 : 3 ≤ P := by
        have : (0 : ℝ) ≤ ((l : ℝ) + 1) * 13 ^ (2 * l) := by positivity
        linarith
      have h4 : 1 ≤ P ^ (4 * l + 1) := one_le_pow₀ hP1
      have h5 : 1 ≤ P ^ 5 := one_le_pow₀ hP1
      have h6 : P ^ (4 * l + 7) = P ^ (4 * l + 1) * P ^ 5 * P := by
        rw [← pow_add, ← pow_succ]
      have h7 : 1 ≤ P ^ (4 * l + 1) * P ^ 5 := one_le_mul_of_one_le_of_one_le h4 h5
      have h8 : P ^ (4 * l + 1) ≤ P ^ (4 * l + 1) * P ^ 5 := le_mul_of_one_le_right (pow_nonneg hP0.le _) h5
      have h9 := mul_le_mul_of_nonneg_left hP3 (zero_le_one.trans h7)
      rw [h6, mul_add, mul_one]
      linarith
    calc vecNorm2 w ≤ vecNorm2 d + vecNorm2 (res (shellSet x₀ l) Uf) := by
          conv_lhs => rw [h1]
          exact vecNorm2_add_le _ _
      _ ≤ vecNorm2 d + P ^ (4 * l + 1) * ((1 + P ^ 5) * vecNorm2 d) := add_le_add_right h2 _
      _ = (1 + P ^ (4 * l + 1) * (1 + P ^ 5)) * vecNorm2 d := by ring
      _ ≤ P ^ (4 * l + 7) * vecNorm2 d := mul_le_mul_of_nonneg_right h3 (vecNorm2_nonneg _)
  -- the Ward identity on the exterior
  have hward : (P ^ 2)⁻¹ * vecNorm2 d ^ 2 ≤ z.im * vecNorm2 y ^ 2 := by
    have h1 := hPSD.dotProduct_mulVec_nonneg d
    have h2 : star h ⬝ᵥ (matImPart E *ᵥ h) = ((z.im * vecNorm2 y ^ 2 : ℝ) : ℂ) := by
      have h3 : matImPart E = (matImPart (matResolvent (compress H' 𝓑ᶜ) z)).submatrix e e := by
        rw [← hEsub]
        ext a b
        simp only [matImPart, Matrix.conjTranspose_submatrix, Matrix.submatrix_apply, Matrix.smul_apply,
          Matrix.sub_apply]
        rfl
      rw [h3, ← hg'e, ← form_submatrix heinj _ g' hg'0, form_resolvent hD hz, ← hyR]
    rw [Matrix.sub_mulVec, dotProduct_sub, form_conj, ← hh, h2, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul,
      star_dotProduct_self, smul_eq_mul, ← ofReal_mul, ← ofReal_sub, zero_le_real, sub_nonneg] at h1
    exact h1
  have hyU : vecNorm2 y ≤ vecNorm2 U := by
    refine le_of_sq_le_sq ?_ (vecNorm2_nonneg _)
    rw [vecNorm2_sq, vecNorm2_sq, Finset.sum_coe_sort 𝓑ᶜ fun a => ‖U a‖ ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h1 : vecNorm2 w ^ 2 ≤ P ^ (8 * l + 14) * vecNorm2 d ^ 2 := by
    refine (pow_le_pow_left₀ (vecNorm2_nonneg _) hwd 2).trans_eq ?_
    ring
  have h2 : (P ^ (8 * l + 16))⁻¹ * vecNorm2 w ^ 2 ≤ (P ^ 2)⁻¹ * vecNorm2 d ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_nonneg hP0.le _))).trans_eq ?_
    have h3 : P ^ (8 * l + 16) = P ^ (8 * l + 14) * P ^ 2 := by rw [← pow_add]
    rw [h3, mul_inv, mul_comm (P ^ (8 * l + 14))⁻¹, mul_assoc, ← mul_assoc (P ^ (8 * l + 14))⁻¹,
      inv_mul_cancel₀ (pow_ne_zero _ hP0.ne'), one_mul]
  exact h2.trans (hward.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm2_nonneg _) hyU 2) hz.le))

/-! ### The lemma -/

theorem proof : QD.M14Exterior.Stmt → QD.M14Hopping.Stmt → QD.Levelcount.Stmt → QD.M14Elimination.Stmt := by
  intro _ _ _ l
  refine ⟨((8 * l + 16 : ℕ) : ℝ), Nat.cast_pos.2 (Nat.succ_pos _), fun ν₅ νe hν₅ hνe hle => ?_⟩
  set X : ℝ := ((l : ℝ) + 1) * 13 ^ (2 * l) + 3 with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨max (Real.exp 1) (X ^ ν₅⁻¹), fun J hJ M _ E hE1 hE2 x₀ Λ' hΛ H' hH' hrange => ?_⟩
  intro 𝓑 Ge ImGe _ hGn hW hPSD hC hWn
  have hJe : Real.exp 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ1 : 1 ≤ J := (Real.one_le_exp zero_le_one).trans hJe
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ1
  have hJpos : 0 < J := zero_lt_one.trans_le hJ1
  have hlog : 1 ≤ Real.log J := (Real.le_log_iff_exp_le hJpos).2 hJe
  set P := J ^ ν₅ with hPdef
  set Q := J ^ νe with hQdef
  have hQ : 1 ≤ Q := Real.one_le_rpow hJ1 hνe.le
  have hQP : Q ≤ P := Real.rpow_le_rpow_of_exponent_le hJ1 hle
  have hPX : X ≤ P := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) ((le_max_right _ _).trans hJ) hν₅.le
    rwa [Real.rpow_inv_rpow hX0 hν₅.ne'] at h
  have hP1 : 1 ≤ P := hQ.trans hQP
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hPinv : J ^ (-ν₅) = P⁻¹ := Real.rpow_neg hJ0 _
  have hP2 : J ^ (-(2 * ν₅)) = (P ^ 2)⁻¹ := by
    rw [Real.rpow_neg hJ0, mul_comm, Real.rpow_mul hJ0, Real.rpow_two]
  have hPn : ∀ n : ℕ, J ^ ((n : ℝ) * ν₅) = P ^ n := fun n => by
    rw [mul_comm, Real.rpow_mul hJ0, Real.rpow_natCast]
  have hQ3 : J ^ (3 * νe) = Q ^ 3 := by
    rw [mul_comm, Real.rpow_mul hJ0]
    exact Real.rpow_natCast Q 3
  obtain ⟨hzim, hz4⟩ := QD.Lib.DirectionsCore.shift_facts (E := E) hJpos hlog
    (abs_le.2 ⟨by linarith, by linarith⟩)
  set K := cubeToMat H' with hK
  have hKherm : ∀ a b, star (K a b) = K b a := by
    intro a b
    rw [hK]
    unfold cubeToMat
    by_cases ha : a.1 ∈ Λ'
    · by_cases hb : b.1 ∈ Λ'
      · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha]
        exact hH'.apply _ _
      · rw [dite_eq_left ha, dite_eq_right hb, dite_eq_right hb, star_zero]
    · rw [dite_eq_right ha, star_zero]
      by_cases hb : b.1 ∈ Λ'
      · rw [dite_eq_left hb, dite_eq_right ha]
      · rw [dite_eq_right hb]
  have hKrange : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0 := by
    intro a b h
    rw [hK]
    unfold cubeToMat
    split_ifs
    · exact hrange _ _ h
    · rfl
    · rfl
  have hW' : ∀ k ≤ l, P⁻¹ ≤ leastSingularValue (hoppingBlock H' x₀ k) := fun k hk => hPinv ▸ hW k hk
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz' : 0 ≤ z.im ∧ ‖z‖ ≤ 4 := by
      rcases hz with rfl | hz
      · refine ⟨(ofReal_im E).ge, ?_⟩
        rw [norm_real, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [Set.mem_singleton_iff.1 hz]
        exact ⟨hzim.le, hz4⟩
    set A := ballMatrix K x₀ l z with hA
    have hlow : ∀ u, vecNorm2 u ≤ P ^ (4 * l + 1) * vecNorm2 (A *ᵥ u) := fun u => by
      refine ball_lower hKherm hKrange x₀ l hz'.1 hz'.2 hQ hQP (by linarith) (fun k hk => ?_) hC u
      exact hW' k hk.le
    have hunit : IsUnit A := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv
      have h := hlow (u - v)
      have h0 : vecNorm2 (A *ᵥ (u - v)) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self, vecNorm2_eq_norm, WithLp.toLp_zero, norm_zero]
      rw [h0, mul_zero, vecNorm2_eq_norm] at h
      have h1 := norm_le_zero_iff.1 h
      rw [WithLp.toLp_eq_zero] at h1
      exact sub_eq_zero.1 h1
    refine ⟨hunit, matOpNorm_le_of_vecNorm2 _ (Real.rpow_nonneg hJ0 _) fun y => ?_⟩
    have h := hlow (A⁻¹ *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      Matrix.one_mulVec] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (vecNorm2_nonneg _))
    rw [hPn]
    exact pow_le_pow_right₀ hP1 (by omega)
  · set G := scalarResolvent J E H' with hG
    set Cp := shellBall x₀ (l + 1) with hCp
    set T := matCompress (cubeToMat (matImPart G)) Cp Cp with hT
    set R := shellLoad K x₀ l with hR
    set ι : Cp × Fin M → Λ' × Fin M := fun a => (⟨a.1.1, hΛ a.1.2⟩, a.2) with hι
    have hιinj : Function.Injective ι := by
      intro a b hab
      have h2 := Prod.ext_iff.1 hab
      exact Prod.ext (Subtype.ext (congrArg (fun x : Λ' => x.1) h2.1)) h2.2
    have hTsub : T = (matImPart G).submatrix ι ι := by
      ext a b
      change cubeToMat (matImPart G) (a.1.1, a.2) (b.1.1, b.2) = _
      rw [cubeToMat, dite_eq_left (hΛ a.1.2), dite_eq_left (hΛ b.1.2)]
      rfl
    have hTherm : T.IsHermitian := hTsub ▸ (QD.Lib.ImaginaryTools.isHermitian_matImPart G).submatrix ι
    have hherm : (Rᴴ * T * R - ((J ^ (-(((8 * l + 16 : ℕ) : ℝ) * ν₅)) : ℝ) : ℂ) • 1).IsHermitian := by
      refine (Matrix.isHermitian_conjTranspose_mul_mul R hTherm).sub ?_
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_def, conj_ofReal]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w => ?_
    set wf := zext (shellSet x₀ l) w with hwf
    set F : Site × Fin M → ℂ := fun a => if a.1 ∈ shellSet x₀ l then I * wf a
      else if a.1 ∈ shellSet x₀ (l + 1) then app K (shellSet x₀ l) wf a else 0 with hF
    set FΛ : Λ' × Fin M → ℂ := fun a => F (a.1.1, a.2) with hFΛ
    have hRw : R *ᵥ w = res Cp F := by
      funext a
      have hw : ∀ b : shellSet x₀ l × Fin M, w b = wf (b.1.1, b.2) := fun b => (congrFun (res_zext _ w) b).symm
      change ∑ b, R a b * w b = F (a.1.1, a.2)
      by_cases haS : a.1.1 ∈ shellSet x₀ l
      · have haT : a.1.1 ∉ shellSet x₀ (l + 1) := fun c => by
          have h1 := mem_shellSet.1 haS
          have h2 := mem_shellSet.1 c
          omega
        rw [Finset.sum_eq_single (⟨⟨a.1.1, haS⟩, a.2⟩ : shellSet x₀ l × Fin M)]
        · simp only [hR, shellLoad, and_self, ite_true, hF, ite_eq_left haS, hw]
        · intro b _ hb
          have hne : ¬ (a.1.1 = b.1.1 ∧ a.2 = b.2) := fun c =>
            hb (Prod.ext (Subtype.ext c.1.symm) c.2.symm)
          simp only [hR, shellLoad, ite_eq_right hne, ite_eq_right haT, zero_mul]
        · exact fun c => absurd (Finset.mem_univ _) c
      · have hne : ∀ b : shellSet x₀ l × Fin M, ¬ (a.1.1 = b.1.1 ∧ a.2 = b.2) := fun b c => haS (c.1 ▸ b.1.2)
        simp only [hR, shellLoad, ite_eq_right (hne _), hF, ite_eq_right haS]
        split_ifs
        · refine (Finset.sum_congr rfl fun b _ => ?_).trans
            (sum_orbitals (shellSet x₀ l) fun b => K (a.1.1, a.2) b * wf b)
          rw [hw]
        · simp only [zero_mul, Finset.sum_const_zero]
    have hFΛ0 : ∀ b ∉ Set.range ι, FΛ b = 0 := by
      intro b hb
      have hbC : b.1.1 ∉ Cp := fun c => hb ⟨(⟨b.1.1, c⟩, b.2), rfl⟩
      have hbS : b.1.1 ∉ shellSet x₀ l := fun c => hbC (mem_shellBall.2 (by
        have := mem_shellSet.1 c
        omega))
      have hbT : b.1.1 ∉ shellSet x₀ (l + 1) := fun c => hbC (mem_shellBall.2 (mem_shellSet.1 c).le)
      simp only [hFΛ, hF, ite_eq_right hbS, ite_eq_right hbT]
    have hform : star (R *ᵥ w) ⬝ᵥ (T *ᵥ (R *ᵥ w)) =
        (((scalarShift J E).im * vecNorm2 (matResolvent H' (scalarShift J E) *ᵥ FΛ) ^ 2 : ℝ) : ℂ) := by
      have e1 : R *ᵥ w = FΛ ∘ ι := hRw
      rw [e1, hTsub, ← form_submatrix hιinj _ FΛ hFΛ0]
      exact form_resolvent hH' hzim FΛ
    have hGenorm : matOpNorm (matCompress Ge (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) ≤ Q ^ 3 := hQ3 ▸ hGn
    have hPSD' : ((hoppingBlock H' x₀ l)ᴴ * matImPart (matCompress Ge (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) *
        hoppingBlock H' x₀ l - (((P ^ 2)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := hP2 ▸ hPSD
    have hlow := imaginary_lower (M := M) hΛ hH' hrange hzim hz4 hQ hQP hPX 𝓑 (fun a => by
        simp only [𝓑, orbitalsOf, Finset.mem_product, Finset.mem_filter, Finset.mem_attach, Finset.mem_univ,
          true_and, and_true])
      (matCompress Ge (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) (fun a b a' b' h1 h2 h3 h4 => by
        change Ge (a.1.1, a.2) (b.1.1, b.2) = _
        change ∑ c : (𝓑ᶜ : Finset (Λ' × Fin M)), ∑ c' : (𝓑ᶜ : Finset (Λ' × Fin M)),
          (if c.1.1.1 = a.1.1 ∧ c.1.2 = a.2 ∧ c'.1.1.1 = b.1.1 ∧ c'.1.2 = b.2 then
            deletedResolvent H' (scalarShift J E) 𝓑 c c' else 0) = _
        have huniq : ∀ (c d : (𝓑ᶜ : Finset (Λ' × Fin M))), c.1.1.1 = d.1.1.1 → c.1.2 = d.1.2 → c = d :=
          fun c d e1 e2 => Subtype.ext (Prod.ext (Subtype.ext e1) e2)
        rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
        · rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
        · intro c' _ hc'
          exact ite_eq_right fun c => hc' (huniq _ _ (c.2.2.1.trans h3.symm) (c.2.2.2.trans h4.symm))
        · exact fun c => absurd (Finset.mem_univ _) c
        · intro c _ hc
          exact Finset.sum_eq_zero fun c' _ =>
            ite_eq_right fun e => hc (huniq _ _ (e.1.trans h1.symm) (e.2.1.trans h2.symm))
        · exact fun c => absurd (Finset.mem_univ _) c)
      hGenorm hW' hPSD' hC hWn w
    rw [Matrix.sub_mulVec, dotProduct_sub, form_conj, hform, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      star_dotProduct_self, smul_eq_mul, ← ofReal_mul, ← ofReal_sub, zero_le_real, sub_nonneg,
      Real.rpow_neg hJ0, hPn]
    exact hlow

end QD.M14Elimination
