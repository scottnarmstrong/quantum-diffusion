module

public import QD.Proofs.M6Rows.Final
public import QD.Proofs.M6Rows.Common
public import QD.Proofs.M6Rows.PathRun
public import QD.Lib.M8TailShared

/-!
# Lemma 10.11: the bound on one good path

For one configuration and one `ω` whose Brownian coordinates are continuous and start at zero, and on which the event of
Lemma 10.6 holds: at every live time `s`, a row plus a column of `Z_s` is at most `ε √h(s)`, once `bnd ≤ ε/2`.
The facts on `[0, s]` are those of `Live` at the earlier times.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*}

open QD.Lib.M8TailShared (walk_symm)

variable {cd : Cond} {E η A₁ Cpr q CH Cmom Cop Bh Cf' R₀ Cqr ϱ ε : ℝ} {m : ℂ} {k : Consts}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω} {gp : ℝ≥0 → Ω → Λ → ℂ}

/-- **The bound on one good path.** -/
lemma omega_rows (hStab : QD.Stability.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) (hA₁ : A₁ < 2) (hE : |E| ≤ A₁)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
    (hc₀ : k.c₀ = √((4 - A₁ ^ 2) / 64)) (hc₀0 : 0 < k.c₀) (hCpr : 1 ≤ Cpr) (hq : 41 ≤ q)
    (hCf' : 0 ≤ Cf') (hCm : k.Cm = (Cpr * q) ^ k.ϑ * Cf') (hCpos : 0 ≤ k.Cpos) (hCK : 0 ≤ k.CK) (hCf : 0 ≤ k.Cf)
    (hCc : 0 ≤ k.Cc) (hCosc : 0 ≤ k.Cosc) (hϑ0 : 0 ≤ k.ϑ) (hϑ1 : k.ϑ ≤ 1)
    (hRef : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < 1 - t + η → heightLength (1 - t) η ≤ Bh →
      IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix cd Λ)) ∧
      ∀ x y : Λ, (walkKernel (walkMatrix cd Λ) t m (conj m) x y).im = 0 ∧
        0 ≤ (walkKernel (walkMatrix cd Λ) t m (conj m) x y).re ∧
        (walkKernel (walkMatrix cd Λ) t m (conj m) x y).re ≤ k.CK * M6.sqProfile Cpr q (heightLength (1 - t) η) x.1 y.1)
    (hOsc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < 1 - t + η → heightLength (1 - t) η ≤ Bh → ∀ x y : Λ,
      √(∑ w, ‖walkKernel (walkMatrix cd Λ) t m (conj m) x w - walkKernel (walkMatrix cd Λ) t m (conj m) y w‖ ^ 2) ≤
        k.Cosc * √(heightLength (1 - t) η) * min 1 (((1 + (supDist x.1 y.1 : ℝ)) / heightLength (1 - t) η) ^ k.ϑ))
    (hProf : ∀ h, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ≤ k.Cf * h ^ 2 ∧
      ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ^ 2 ≤ k.Cf * h)
    (hProf' : ∀ h, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile (Cpr * q / (q - 1)) (q - 1) h x y ≤ Cf' * h ^ 2)
    (hA : ContA (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) η m R₀ k.Cc)
    (heR : (M : ℝ) ^ (-0.49 : ℝ) ≤ R₀) (he1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1)
    (hWard : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (η = 0 → t < 1) → heightLength (1 - t) η ≤ Bh → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
      IsRangeOne H' → ∀ g : Λ → ℂ, Branch (walkMatrix cd Λ) E η H' t g →
      M6.StoppingBounds (walkMatrix cd Λ) Cpr q CH k.Cpos Cmom Cop t η ⟨E, η⟩ m H' g →
      WardPair (walkMatrix cd Λ) (1 - t) (η : ℂ) (fun x => ((g x).im : ℂ))
        (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, η⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, η⟩ g)ᴴ))
    (hstart : Branch (walkMatrix cd Λ) E η (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 0 (fun _ => m) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (walkMatrix cd Λ) 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    (hcl : ∀ (Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ 1 → (η = 0 → s₁ < 1) →
      heightLength (1 - s₁) η ≤ Bh → ContinuousOn Hp (Icc 0 s₁) → Hp 0 = 0 →
      (∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t)) →
      (∀ t, 0 ≤ t → t < s₁ → ∃ g, Branch (walkMatrix cd Λ) E η (Hp t) t g ∧
        M6.StoppingBounds (walkMatrix cd Λ) Cpr q CH k.Cpos Cmom Cop t η ⟨E, η⟩ m (Hp t) g) →
      ∃ g' : ℝ → Λ → ℂ, ContinuousOn g' (Icc 0 s₁) ∧ ∀ t ∈ Icc 0 s₁, Branch (walkMatrix cd Λ) E η (Hp t) t (g' t))
    (hWc : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω)
    (hW0 : ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0)
    (hRep : ∀ s : ℝ≥0, (∀ u : ℝ≥0, u ≤ s → (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) η ≤ Bh ∧
        Branch (walkMatrix cd Λ) E η (hermitianBM (walkMatrix cd Λ) W u ω) u (gp u ω) ∧
        M6.StoppingBounds (walkMatrix cd Λ) Cpr q CH k.Cpos Cmom Cop u η ⟨E, η⟩ m (hermitianBM (walkMatrix cd Λ) W u ω)
          (gp u ω)) →
      ∀ sa : ℝ≥0, sa ≤ s → ∀ x y : Λ,
        ‖(Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) s -
          Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) sa) x y -
          timeIntegral (fun u => (Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω)
            (fun v => gp v ω) u * cplx (walkMatrix cd Λ) * Xn (walkMatrix cd Λ) ⟨E, η⟩
              (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) u) x y) sa s‖ ≤
          Cqr * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1)
    (hCqr : 0 ≤ Cqr) (hϱ : 1 ≤ ϱ)
    (hb : k.bnd (Cqr * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M)) ((M : ℝ) ^ (-0.49 : ℝ)) ϱ ≤ ε / 2)
    (s : ℝ≥0) (hlive : ∀ u : ℝ≥0, u ≤ s → (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) η ≤ Bh ∧
        Branch (walkMatrix cd Λ) E η (hermitianBM (walkMatrix cd Λ) W u ω) u (gp u ω) ∧
        M6.StoppingBounds (walkMatrix cd Λ) Cpr q CH k.Cpos Cmom Cop u η ⟨E, η⟩ m (hermitianBM (walkMatrix cd Λ) W u ω)
          (gp u ω))
    (x y : Λ) :
    √(∑ w, ‖(Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) s -
        walkKernel (walkMatrix cd Λ) s m (conj m)) x w‖ ^ 2) +
      √(∑ w, ‖(Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) s -
        walkKernel (walkMatrix cd Λ) s m (conj m)) w y‖ ^ 2) ≤ ε * √(heightLength (1 - s) η) := by
  set S := walkMatrix cd Λ with hSdef
  have hsym : (cplx S)ᵀ = cplx S := walk_symm cd
  obtain ⟨hs1, hs1', -, -, -⟩ := hlive s le_rfl
  have hτ : 0 < 1 - (s : ℝ) + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs1' h.symm]
  have hu : ∀ u ∈ Icc 0 (s : ℝ), u ≤ 1 ∧ (η = 0 → u < 1) ∧ heightLength (1 - u) η ≤ Bh := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_toNNReal hu
    have h := hlive _ h1
    rw [h2] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hτu : ∀ u ∈ Icc 0 (s : ℝ), 0 < 1 - u + η := fun u hu' => by linarith [hu'.2]
  have C := mk_common (s := (s : ℝ)) (fun x j => hcs.le.trans (hcd x j)) hdeg hA₁ hE hη0 hη1 hm hc₀ hc₀0 s.2 hs1 hτ
    hCpr hq (fun u hu' => hRef u hu'.1 (hu u hu').1 (hτu u hu') (hu u hu').2.2)
    (hOsc s s.2 hs1 hτ (hlive s le_rfl).2.2.1) hProf hProf' hCf' hCm hCpos hCK hCf hCc hCosc hϑ0 hϑ1
  have hlv : ∀ v ≤ s, ∀ u : ℝ≥0, u ≤ v → _ := fun v hv u huv => hlive u (huv.trans hv)
  have hward : ∀ v ≤ s, WardPair S (1 - v) (η : ℂ) (fun x => ((gp v ω x).im : ℂ))
      (Xn S ⟨E, η⟩ (fun v => hermitianBM S W v ω) (fun v => gp v ω) v) := fun v hv => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hlive v hv
    exact hWard v v.2 h1 h2 h3 _ (path_hermitian S W ω v).1 (path_hermitian S W ω v).2 _ h4 h5
  obtain ⟨hcont, hzero⟩ := path_facts hStab hcs hcs' hbox hcd hdeg hM hη0 (msc_pack hA₁ hE hη0 hη1 hm).2.2.2.2.1 hWc hW0
    (s := s) (gp := gp) (fun u hu' => ⟨(hlive u hu').1, (hlive u hu').2.1, (hlive u hu').2.2.2.1, (hlive u hu').2.2.2.2⟩)
    hstart fun Hp h1 h2 h3 h4 => hcl Hp s s.2 hs1 hs1' (hlive s le_rfl).2.2.1 h1 h2 h3 h4
  have OX := orient_X (H := fun v => hermitianBM S W v ω) (g := fun v => gp v ω) C hsym hA (by positivity) heR
    (fun v hv => (hlive v hv).2.2.2.2) (fun v hv => (hlive v hv).2.2.2.2.2.1) (fun v hv => (hlive v hv).2.2.2.2.2.2.2.1)
    hward (fun v hv sa hsa x y => hRep v (hlv v hv) sa hsa x y) hcont hzero
  have OT := OX.transpose hsym (fun u p w => sqProfile_symm _ _ _ _ _) fun u hu' => by
    obtain ⟨h1, h2⟩ := mem_toNNReal hu'
    have h := (hward _ h1).2
    rw [h2] at h
    exact h
  have h := rows_final C OX OT hsym (by positivity) (by positivity) he1 hϱ hb x y
  simpa using h

end QD.M6Rows
