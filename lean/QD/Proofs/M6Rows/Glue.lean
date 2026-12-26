module

public import QD.Proofs.M6Rows.Cont
public import QD.Proofs.M6Rows.Facts
public import QD.Defs.M6.Stopping
public import QD.Defs.M2.ItoIntegral
public import QD.Lib.VStarConj
public import QD.Lib.RealTEq
public import QD.Lib.SpecGapConj
public import QD.Lib.SupDist

/-!
# Lemma 10.11: the facts `Orient` of the path `X⁺`

The path in real time, `P u = X⁺_{u⁺}` (`Xr`), and its facts from the stopping bounds ((10.10): the entries, the trace
field near `m`, the distance from the walk), the Ward pair (`QD.M6TostopClaim`), Proposition 5.9 (A) ((10.41)), the
forcing (Lemma 10.6), the continuity of the path and the start `X⁺_0 = K_0`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `X⁺` at the time `v`, from the input `H_v` and the trace field `g_v`. -/
noncomputable def Xn (S : Matrix Λ Λ ℝ) (z : ℂ) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Λ → ℂ) (v : ℝ≥0) :
    Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent (H v) S v z (g v)) (shiftedResolvent (H v) S v z (g v))ᴴ

/-- The distance from the walk of (10.10), as the distance of Proposition 5.9. -/
lemma distFromWalk_eq (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (t E η : ℝ) (m : ℂ) (g : Λ → ℂ) (X : Matrix Λ Λ ℂ) :
    distFromWalk S 𝒬 t ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) m (conj m) g (fun x => conj (g x)) X =
      distOpp S 𝒬 (1 - t) (η : ℂ) (m.im : ℂ) (fun x => ((g x).im : ℂ)) X (fun _ => (m.im : ℂ))
        (walkKernel S t m (conj m)) := by
  unfold distFromWalk
  rw [QD.Lib.SpecGapConj.specGap_conj, QD.Lib.VStarConj.vStarPair_conj,
    QD.Lib.RealTEq.traceGap_conj]

lemma sqProfile_symm (Cpr q h : ℝ) (x y : Fin 3 → ℤ) : M6.sqProfile Cpr q h x y = M6.sqProfile Cpr q h y x := by
  unfold M6.sqProfile
  rw [QD.Lib.SupDist.supDist_comm]

variable {S : Matrix Λ Λ ℝ} {E η : ℝ} {m : ℂ} {k : Consts} {s : ℝ≥0} {ε₁ e R₀ Cpr q CH Cmom Cop : ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ}

lemma mem_toNNReal {u : ℝ} (hu : u ∈ Icc 0 (s : ℝ)) : u.toNNReal ≤ s ∧ ((u.toNNReal : ℝ≥0) : ℝ) = u :=
  ⟨Real.toNNReal_le_iff_le_coe.2 hu.2, Real.coe_toNNReal u hu.1⟩

/-- **The facts `Orient` of `X⁺`.** -/
lemma orient_X (C : Common S η m k s (fun u p w => M6.sqProfile Cpr q (heightLength (1 - u) η) p.1 w.1))
    (hsym : (cplx S)ᵀ = cplx S) {𝒬 : Matrix Λ Λ ℂ} (hA : ContA S 𝒬 η m R₀ k.Cc) (he0 : 0 ≤ e) (heR : e ≤ R₀)
    (hSB : ∀ v ≤ s, M6.StoppingBounds S Cpr q CH k.Cpos Cmom Cop v η ⟨E, η⟩ m (H v) (g v))
    (hdist : ∀ v ≤ s, distFromWalk S 𝒬 v ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) m (conj m) (g v) (fun x => conj (g v x))
      (Xn S ⟨E, η⟩ H g v) ≤ ENNReal.ofReal e)
    (hnear : ∀ v ≤ s, ∀ x, ‖g v x - m‖ ≤ e)
    (hward : ∀ v ≤ s, WardPair S (1 - v) (η : ℂ) (fun x => ((g v x).im : ℂ)) (Xn S ⟨E, η⟩ H g v))
    (hforce : ∀ v ≤ s, ∀ sa ≤ v, ∀ x y : Λ, ‖(Xn S ⟨E, η⟩ H g v - Xn S ⟨E, η⟩ H g sa) x y -
      timeIntegral (fun u => (Xn S ⟨E, η⟩ H g u * cplx S * Xn S ⟨E, η⟩ H g u) x y) sa v‖ ≤
        ε₁ * M6.sqProfile Cpr q (heightLength (1 - v) η) x.1 y.1)
    (hcont : ∀ p w, ContinuousOn (fun u : ℝ => Xn S ⟨E, η⟩ H g u.toNNReal p w) (Icc 0 (s : ℝ)))
    (hzero : Xn S ⟨E, η⟩ H g 0 = walkKernel S 0 m (conj m)) :
    Orient S η m k ε₁ e s (fun u : ℝ => Xn S ⟨E, η⟩ H g u.toNNReal) (fun u : ℝ => g u.toNNReal)
      (fun u p w => M6.sqProfile Cpr q (heightLength (1 - u) η) p.1 w.1) := by
  refine ⟨fun u hu p w => ?_, fun u hu => ?_, fun u hu => hnear _ (mem_toNNReal hu).1, fun sa hsa u hu => ?_,
    fun u hu sa hsa p w => ?_, hcont, by simpa using hzero⟩
  · obtain ⟨h1, h2⟩ := mem_toNNReal hu
    have h := (hSB _ h1).2.2.2.2.2.1 p w
    rw [h2] at h
    unfold Xn
    rw [norm_twoRes_eq, h2]
    exact h
  · obtain ⟨h1, h2⟩ := mem_toNNReal hu
    have h := (hward _ h1).1
    rw [h2] at h
    exact h
  · obtain ⟨h1, h2⟩ := mem_toNNReal hsa
    have hd := hdist _ h1
    rw [distFromWalk_eq, h2] at hd
    have hw := (hward _ h1)
    rw [h2] at hw
    exact C.cont_bound hsym hA (C.Cc) he0 hsa hw hd heR hu
  · obtain ⟨h1, h2⟩ := mem_toNNReal hu
    obtain ⟨h3, h4⟩ := mem_toNNReal (s := u.toNNReal) ⟨hsa.1, h2.symm ▸ hsa.2⟩
    have h := hforce _ h1 _ h3 p w
    unfold timeIntegral at h
    rw [h2, h4] at h
    exact h

end QD.M6Rows
