module

public import QD.Lib.M9TransportShared
public import QD.Proofs.M9Transport.Strict
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools
public import QD.Lib.Walk
public import QD.Defs.M6.Initial
public import QD.Defs.M6.Profiles
public import QD.Lib.Semicircle

/-!
# Lemma 14.8, the first step: the deterministic part

`diag_lower`: a lower bound of `Im G₀` survives a change of norm at most `d` ("the block changes starting at `M^b`").
`strictAt_of_parts`: the strict family `StrictAt` from the initial estimate of Proposition 12.4 on the singleton grid,
the
Hamiltonian bound, the improved block bound, the diagonal lower bound, the displacement errors and the grid change.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Transport.FirstStep

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma matImPart_eq_add (A B : Matrix (Fin M) (Fin M) ℂ) : matImPart A = matImPart B + matImPart (A - B) := by
  simp only [matImPart, Matrix.conjTranspose_sub, ← smul_add]
  congr 1
  abel

/-- A lower bound `c` of `Im B` gives the lower bound `r ≤ c - d` of `Im A` when `‖A - B‖ ≤ d`. -/
lemma diag_lower {A B : Matrix (Fin M) (Fin M) ℂ} {c d r : ℝ} (hB : (matImPart B - ((c : ℝ) : ℂ) • 1).PosSemidef)
    (hd0 : 0 < d) (hd : ‖A - B‖ ≤ d) (hr : r ≤ c - d) : (matImPart A - ((r : ℝ) : ℂ) • 1).PosSemidef := by
  have hD := (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart (A - B)) hd0
    ((QD.Lib.MatImPart.norm_matImPart_le _).trans hd)).2
  have h3 : (((c - d - r : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 (by linarith))
  have := (hB.add hD).add h3
  convert this using 1
  rw [matImPart_eq_add A B]
  simp only [Complex.ofReal_sub, sub_smul]
  abel

/-- The profile is `1` on the diagonal. -/
lemma profile_self (Cpr q J : ℝ) (x : Fin 3 → ℤ) : profile Cpr q J x x = 1 := by
  simp [profile, QD.Lib.Walk.supDist_self]

/-- **The strict family from its parts** (proof of Lemma 14.8). -/
theorem strictAt_of_parts {S : Matrix Λ Λ ℝ} {Cpr q₀ Cemp ν₀ Jm μ err : ℝ} {𝒢 : Finpartition Λ} {z : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hIE : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ Jm err (M6.singletonGrid Λ) [z] H)
    (hR : 1 ≤ Jm ^ (0.8 * ν₀)) (herr : err ≤ μ) (hnorm : matOpNorm H ≤ Jm ^ (0.8 * ν₀))
    (hpart : ∀ g, IsUpperSolution H S (timeOf Jm) z g →
      (∀ x y, matOpNorm (block (shiftedResolvent H S (timeOf Jm) z g) x y) ≤
          Jm ^ (0.8 * ν₀) * profile Cpr q₀ Jm x.1 y.1) ∧
      (∀ x, (matImPart (block (shiftedResolvent H S (timeOf Jm) z g) x x) -
          (((Jm ^ (0.8 * ν₀))⁻¹ : ℝ) : ℂ) • 1).PosSemidef) ∧
      (∀ i, displacementError (tauOf Jm) z.im i
        (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ)
        (walkKernel S (timeOf Jm) (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 5) ∧
      (distFromWalk S (cellAverage (M6.singletonGrid Λ)) (timeOf Jm) z (conj z) (scStieltjes z)
          (scStieltjes (conj z)) g (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ) ≤
          ENNReal.ofReal err →
        distFromWalk S (cellAverage 𝒢) (timeOf Jm) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
          (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ) ≤
          ENNReal.ofReal μ)) :
    StrictAt S Cpr q₀ Cemp ν₀ Jm μ 𝒢 z H := by
  obtain ⟨hH, hr, gU, hsol, -, hexc, hdist, -⟩ := hIE
  have hz : z ∈ [z] := List.mem_singleton_self z
  obtain ⟨hblk, hlow, hdisp, hgrid⟩ := hpart (gU z) (hsol z hz)
  refine ⟨hH, hr, gU z, hsol z hz, ⟨hnorm, fun x => ⟨hlow x, ?_⟩, hblk⟩, ?_, ?_, ?_, hdisp⟩
  · have hb := hblk x x
    rw [profile_self, mul_one] at hb
    have hb' : ‖block (shiftedResolvent H S (timeOf Jm) z (gU z)) x x‖ ≤ Jm ^ (0.8 * ν₀) := hb
    exact (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart _)
      (by linarith) ((QD.Lib.MatImPart.norm_matImPart_le _).trans hb')).1
  · intro Q hQ hs
    obtain ⟨h1, h2⟩ := hexc z hz Q hQ hs
    exact ⟨h1.trans herr, h2.trans herr⟩
  · exact hgrid (hdist z hz z hz).1
  · exact (hdist z hz z hz).2.trans herr

/-- **The strict family from the events** (proof of Lemma 14.8): the event of Proposition 12.4 at `J_-` (singleton grid),
an upper
solution `g₀` at `s₀ = s_{M^b}` with the diagonal lower bound `C_fix⁻¹` of Proposition 10.3, the block change `L₀^{-1/4}`
of
Proposition 11.6 from `s₀` to `s_{J_-}`, the Hamiltonian bound and the grid change. -/
theorem strictAt_of_events {S : Matrix Λ Λ ℝ} {Cpr q₀ Cemp ν₀ Jm μ err L₀ Cfix s₀ : ℝ} {𝒢 : Finpartition Λ} {z : ℂ}
    {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hIE : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ Jm err (M6.singletonGrid Λ) [z] H)
    (hEx : ∀ g, IsUpperSolution H S (timeOf Jm) z g →
      (∀ i : Fin 3, displacementError (tauOf Jm) z.im i
          (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ)
          (walkKernel S (timeOf Jm) (scStieltjes z) (conj (scStieltjes z))) < 1 / 5) ∧
      ∀ x y, matOpNorm (block (shiftedResolvent H S (timeOf Jm) z g) x y) ≤
        Jm ^ (ν₀ / 2) * profile Cpr q₀ Jm x.1 y.1)
    (g₀ : Λ → ℂ)
    (hdiag₀ : ∀ x, (matImPart (block (shiftedResolvent H₀ S s₀ z g₀) x x) - ((Cfix⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hchange : ∀ g, IsUpperSolution H S (timeOf Jm) z g → ∀ x y,
      matOpNorm (block (shiftedResolvent H S (timeOf Jm) z g - shiftedResolvent H₀ S s₀ z g₀) x y) ≤
        L₀ ^ (-(1 / 4 : ℝ)))
    (hnorm : matOpNorm H ≤ Jm ^ (0.8 * ν₀))
    (hgrid : ∀ g : Λ → ℂ,
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) (timeOf Jm) z (conj z) (scStieltjes z)
          (scStieltjes (conj z)) g (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ) ≤
          ENNReal.ofReal err →
        distFromWalk S (cellAverage 𝒢) (timeOf Jm) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
          (fun x => conj (g x))
          (twoRes (shiftedResolvent H S (timeOf Jm) z g) (shiftedResolvent H S (timeOf Jm) z g)ᴴ) ≤
          ENNReal.ofReal μ)
    (hR : 1 ≤ Jm ^ (0.8 * ν₀)) (herr : err ≤ μ) (hν : Jm ^ (ν₀ / 2) ≤ Jm ^ (0.8 * ν₀)) (hL₀ : 0 < L₀)
    (hdiag : (Jm ^ (0.8 * ν₀))⁻¹ ≤ Cfix⁻¹ - L₀ ^ (-(1 / 4 : ℝ))) (hprof : ∀ x y : Λ, 0 ≤ profile Cpr q₀ Jm x.1 y.1) :
    StrictAt S Cpr q₀ Cemp ν₀ Jm μ 𝒢 z H := by
  refine strictAt_of_parts hIE hR herr hnorm fun g hg => ⟨fun x y => ?_, fun x => ?_, fun i => ?_, hgrid g⟩
  · exact ((hEx g hg).2 x y).trans (mul_le_mul_of_nonneg_right hν (hprof x y))
  · have hd : ‖block (shiftedResolvent H S (timeOf Jm) z g) x x - block (shiftedResolvent H₀ S s₀ z g₀) x x‖ ≤
        L₀ ^ (-(1 / 4 : ℝ)) := hchange g hg x x
    exact diag_lower (hdiag₀ x) (Real.rpow_pos_of_pos hL₀ _) hd hdiag
  · rw [QD.Lib.Semicircle.scStieltjes_conj]
    exact ((hEx g hg).1 i).le

end QD.M9Transport.FirstStep
