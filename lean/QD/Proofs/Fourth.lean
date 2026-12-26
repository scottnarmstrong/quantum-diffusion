module

public import QD.Statements.M4.Fourth
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.Operator
public import QD.Statements.M4.Ward
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4FourthparamClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M4.M4RatesClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Eigenbasis
public import QD.Lib.Walk
public import QD.Proofs.Fourth.Calculus
public import QD.Proofs.Fourth.Linear
public import QD.Proofs.Fourth.Terms

/-!
# Proof of `QD.Fourth.Stmt` (Lemma 8.17)

§8.5. `QD.Fourth.Calculus` differentiates `∑ pₓ²`; `QD.Fourth.Linear` has the fibre estimates for the bracket, the walk
bound and `G^* u₁`. Here the inputs are read at the current time and the three terms (linear, quadratic, martingale) are bounded.
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator

namespace QD.Fourth

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.M1Walk.Stmt → QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.M4Coefficients.Stmt →
    QD.Operator.Stmt → QD.Ward.Stmt → QD.Orbitalbounds.Stmt → QD.M4BasicconsClaim.Stmt → QD.M4DriftClaim.Stmt →
    QD.M4FourthparamClaim.Stmt → QD.M4InputsClaim.Stmt → QD.M4RatesClaim.Stmt → QD.ItoFormula.Stmt →
    QD.ItoIntegralExists.Stmt → QD.Fourth.Stmt := by
  intro _ hbr _ _ _ hop hward horb hbas hdri hfp hinp hrat _ _ cstar hcs hcs' a b ha hab hb
  obtain ⟨CI, C0, εI, hCI, hC0, hεI, Hinp⟩ := hinp cstar hcs hcs' a b ha hab hb
  obtain ⟨CB, hCB, Hbr⟩ := hbr C0 hC0
  obtain ⟨CW, hCW, HW⟩ := hward cstar hcs hcs' a b ha hab hb
  obtain ⟨CD, LD, εD, hCD, hLD, hεD, HD⟩ := hdri cstar hcs hcs' a b ha hab hb
  obtain ⟨_, -, HD⟩ := HD 5 (by norm_num)
  obtain ⟨_, -, hop⟩ := hop
  obtain ⟨_, -, Hop⟩ := hop cstar hcs hcs' a b ha hab hb
  set C : ℝ := 32 * ((CB + 1) * (CI + 1) * (CW + 1)) + 8 * CD with hC
  have hP1 : 0 < (CB + 1) * (CI + 1) * (CW + 1) := by positivity
  have hCpos : 0 < C := by positivity
  have hBI : CB * CI * CW ≤ (CB + 1) * (CI + 1) * (CW + 1) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) hCI.le (by linarith)) (by linarith) hCW.le (by positivity)
  have hBI' : CB * CI ≤ (CB + 1) * (CI + 1) * (CW + 1) :=
    (mul_le_mul (by linarith : CB ≤ CB + 1) (by linarith : CI ≤ CI + 1) hCI.le (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hB1 : CB ≤ (CB + 1) * (CI + 1) * (CW + 1) :=
    (by linarith : CB ≤ CB + 1).trans ((le_mul_of_one_le_right (by positivity) (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  refine ⟨C, min εI εD, fun _ => 1, hCpos, lt_min hεI hεD, fun _ => one_pos, ?_⟩
  intro Cw hCw qpol qstar Cd fo fc
  obtain ⟨Lo, hLo, Horb⟩ := horb cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lf, hLf, Hfp⟩ := hfp cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lp, hLp, Hop⟩ := Hop qpol qstar fo
  refine ⟨max (max LD Lo) (max Lf Lp), hLD.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro ν₀ hν₀ hν₀' L hL n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
    hbr0 hbr1 cont J qmax further hlen hcont hjump S z R G₀ G hf h hJ hdf hd wf υ Fams ordOf tk U tests basic ε₂ hε₂ hε₂'
    m hPP hbasic hevo _ _ htests F _ k _ adj ori G' Nf Df x₀ ψ hψ Ξ DΦ itoDrift itoBracket
  have hLD' : LD ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLo' : Lo ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLf' : Lf ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLp' : Lp ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL2 : 2 ≤ L := hLD.trans hLD'
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 hν₀.le
  have hR0 : 0 < R := by linarith
  have hhpos : ∀ t, sIn ≤ t → t ≤ sFin → 0 < 1 - t + η := by
    intro t _ ht
    rcases hη0.eq_or_lt with h0 | h0
    · have := h5 h0.symm
      linarith
    · linarith
  have hfpos : ∀ t, sIn ≤ t → t ≤ sFin → 0 < hf t := fun t ht ht' => Real.rpow_pos_of_pos (hhpos t ht ht') _
  have hh0 : 0 < h := hfpos s h6 h7
  have hhL : L / 2 ≤ h := hbasic.1.2.1
  have hh1 : 1 ≤ h := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := h7.trans h4
  have hsη : η = 0 → s < 1 := fun h0 => h7.trans_lt (h5 h0)
  -- the inputs at the current time
  have hUx : ∀ (x : Λ) (φ : Fin M → ℂ), M3.IsUnitVec φ → R⁻¹ ≤ U x φ ∧ U x φ ≤ R := fun x φ hφ =>
    (hbas cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0 hη1
      s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic.1 x).2.2.2.2.1
      φ hφ
  have hGH : G' = G ∨ G' = Gᴴ := by
    cases adj
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem : ∀ Z, Z = G ∨ Z = Gᴴ → Z ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := fun Z hZ => by
    simpa using hZ
  have hGH' : G'ᴴ = G ∨ G'ᴴ = Gᴴ := by
    rcases hGH with h0 | h0
    · exact Or.inr (by rw [h0])
    · exact Or.inl (by rw [h0, Matrix.conjTranspose_conjTranspose])
  have hγ0 : (if cont then M3.familyDenominators (hdf s)
      else M3.jumpDenominators L (if cont then h else heightLength (1 - s) 0) qstar) 0 = 1 := by
    cases cont
    · simp [M3.jumpDenominators]
    · simp [M3.familyDenominators]
  have horbs := fun Z (hZ : Z = G ∨ Z = Gᴴ) (x : Λ) (φ : Fin M → ℂ) (hφ : M3.IsUnitVec φ) =>
    (Horb ν₀ hν₀ hν₀' L hLo' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
      hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic htests).1 none (Or.inl rfl) Z (hmem Z hZ) x φ hφ 0
      (by simp [multiIndexAbs])
  have hFP : M3.FourthPowerHyp υ h G := fun Z hZ x φ hφ => (horbs Z (by simpa using hZ) x φ hφ).2.1
  have hopn : ‖G‖ ≤ 10 / 9 * R * h ^ 2 :=
    (Hop ν₀ hν₀ hν₀' L hLp' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
      hbr0 hbr1 cont J fc qmax Cd hlen hcont hjump).1 hbasic.1
  have hopn' : ∀ Z, Z = G ∨ Z = Gᴴ → ‖Z‖ ≤ 10 / 9 * R * h ^ 2 := by
    rintro Z (rfl | rfl)
    · exact hopn
    · rwa [Matrix.l2_opNorm_conjTranspose]
  have hυ0 : 0 < υ := by
    change 0 < if cont then M4.upsilonCont R hd h else M4.upsilonJump L
    split_ifs with hct
    · have hd0 : 0 < hd := mul_pos hh0 (lt_of_lt_of_le one_pos (le_trans (hcont hct).2.2.2.2.2.2.1 (le_max_left _ _)))
      exact mul_pos (mul_pos (pow_pos hR0 2) (Real.rpow_pos_of_pos hd0 _)) (inv_pos.2 hh0)
    · exact Real.rpow_pos_of_pos hL0 _
  have hυ1 : υ ≤ 1 := by
    have h8 := (horbs G (Or.inl rfl) x₀ ψ hψ).2.2.1
    refine le_trans (le_mul_of_one_le_right hυ0.le ?_) h8
    change 1 ≤ if cont then M4.fCont h else M4.fJump L
    split_ifs
    · exact Real.one_le_rpow hh1 (by positivity)
    · exact Real.one_le_rpow hL1 (by positivity)
  -- `‖Υ‖`
  have hΥ : ‖M3.upsilonOn S s G Finset.univ‖ ≤ CD * R ^ 150 * υ := by
    have hdisp : M3.DisplacedHyp 5 R 1 υ h (fun j => h ^ j) 0 G := by
      have hk0 : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ 0 → k = 0 := by
        intro k hk
        funext i
        exact (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hk)) i (Finset.mem_univ _)
      refine ⟨⟨fun j => pow_pos hh0 j, pow_zero h⟩, fun h0 => absurd h0 (by norm_num), ?_, le_rfl, by rwa [mul_one], ?_⟩
      · intro k hk
        rw [hk0 k hk]
        have hI : Finset.Iic (0 : Fin 3 → ℕ) = {0} := by
          ext j
          rw [Finset.mem_Iic, Finset.mem_singleton]
          exact nonpos_iff_eq_zero
        have h00 : (0 : Fin 3 → ℕ) - 0 = 0 := funext fun _ => rfl
        rw [hI, Finset.sum_singleton, h00, hI, Finset.sum_singleton, h00]
        simp [splitCoeff, multiIndexFact, multiIndexAbs]
      · intro Z hZ k hk
        have hZ' : Z = G ∨ Z = Gᴴ := by simpa using hZ
        rw [hk0 k hk, displace_zero _ (pow_zero h)]
        refine ⟨?_, fun x => ?_⟩
        · rw [opNorm_eq]
          refine (hopn' Z hZ').trans ?_
          have h9 : R ≤ R ^ 4 := le_self_pow₀ hR1 (by norm_num)
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
        · set φ : Fin M → ℂ := Pi.single ⟨0, hM⟩ 1 with hφ
          have hunit : M3.IsUnitVec φ := by
            rw [M3.IsUnitVec, M3.euclidNormSq, Finset.sum_eq_single (⟨0, hM⟩ : Fin M)]
            · simp [hφ]
            · intro i _ hi
              simp [hφ, hi]
            · simp
          have h9 := (horbs Z hZ' x φ hunit).2.2.2.2
          have h10 : orbDisplaceNorm (if cont then M3.familyDenominators (hdf s)
              else M3.jumpDenominators L (if cont then h else heightLength (1 - s) 0) qstar) 0 Z = Z :=
            displace_zero _ hγ0 Z
          refine le_trans (le_of_eq ?_) (h9.trans ?_)
          · rw [← h10]
            exact congrArg (fun Y => matOpNorm (siteProj M x * Y) + matOpNorm (Y * siteProj M x))
              (by rw [h10]; exact h10.symm ▸ rfl)
          · have h11 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
            exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
    exact (HD ν₀ hν₀ hν₀' L hLD' ε₂ hε₂ (hε₂'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ s h1
      (h2.trans h6) hs1 hsη H₀ H' g₀ g hH0 hH hbr0 hbr1 υ hυ0 hυ1 hbasic.1 hevo.1 hevo.2.1 hevo.2.2.1 hevo.2.2.2.1 1
      (fun j => h ^ j) 0 hdisp hFP G (Set.mem_insert _ _)).2.1
  -- thresholds
  have hU0 : 0 < U x₀ ψ := lt_of_lt_of_le (inv_pos.2 hR0) (hUx x₀ ψ hψ).1
  have hUR := (hUx x₀ ψ hψ).2
  have hfam : ∀ t, sIn ≤ t → t ≤ sFin → cont = true → 0 < hdf t := fun t ht ht' hct =>
    mul_pos (hfpos t ht ht') (lt_of_lt_of_le one_pos (le_trans (hcont hct).2.2.2.2.2.2.1 (le_max_left _ _)))
  have hΞpos : ∀ t, sIn ≤ t → t ≤ sFin → 0 < Ξ t := by
    intro t ht ht'
    change 0 < if cont then M4.wCont (hdf t) (U x₀ ψ) else M4.wJump L (hf t)
    split_ifs with hct
    · exact mul_pos (hfam t ht ht' hct) (pow_pos hU0 2)
    · exact mul_pos (Real.rpow_pos_of_pos hL0 _) (pow_pos (hfpos t ht ht') 2)
  have hw0 : 0 < Ξ s := hΞpos s h6 h7
  set r : ℝ := √(Ξ s) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hw0
  have hr2 : r ^ 2 = Ξ s := Real.sq_sqrt hw0.le
  have hυr : υ * h ≤ R ^ 3 * r :=
    ((Hfp ν₀ hν₀ hν₀' L hLf' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH
      hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic.1).1 x₀ ψ hψ).2
  -- the column and its weights
  set u : Λ × Fin M → ℂ := embed x₀ ψ with hu
  set u₀ : Λ × Fin M → ℂ := G' *ᵥ u with hu₀
  set p : Λ → ℝ := fun x => nsq x u₀ with hp
  have hp0 : ∀ x, 0 ≤ p x := fun x => nsq_nonneg _ _
  have hpc : ∀ x, M3.columnWeight G' x₀ ψ x = p x := fun x => columnWeight_eq_nsq _ _ _ _
  have htest : ∑ x, p x ^ 2 ≤ r ^ 2 := by
    rw [hr2]
    simp only [← hpc]
    change _ ≤ if cont then M4.wCont (hdf s) (U x₀ ψ) else M4.wJump L h
    cases cont
    · have h8 := ((htests G' (hmem G' hGH)).1 x₀ ψ hψ).1
      exact h8.trans_eq (one_mul _)
    · have h8 := ((htests G' (hmem G' hGH)).1 x₀ ψ hψ).1
      exact h8.trans_eq (one_mul _)
  have hwardall := (HW qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4
    h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump hbasic).2
  have hsum1 : ∑ x, p x ≤ 2 * R * h ^ 2 * U x₀ ψ := by
    have h8 := ((hwardall G' (hmem G' hGH) x₀ ψ hψ).1).2.2
    simpa only [hpc] using h8
  have hsum2 : ∑ x, p x ≤ 2 * R ^ 2 * h ^ 2 :=
    hsum1.trans ((mul_le_mul_of_nonneg_left hUR (by positivity)).trans_eq (by ring))
  -- `G^* u₁`
  set v : Λ × Fin M → ℂ := G'ᴴ *ᵥ uOne u₀ with hv
  have hfib : ∀ x t, nsq x (G' *ᵥ t) ≤ 2 * R ^ 2 * h ^ 2 * ∑ j, ‖t j‖ ^ 2 := by
    intro x t
    refine nsq_mulVec_le G' x _ (fun φ hφ => ?_) t
    have h8 := ((hwardall G'ᴴ (hmem _ hGH') x φ hφ).1).2.2
    simp only [columnWeight_eq_nsq] at h8
    exact h8.trans ((mul_le_mul_of_nonneg_left (hUx x φ hφ).2 (by positivity)).trans_eq (by ring))
  have hall : ∀ t : Λ × Fin M → ℂ, ∑ x, nsq x (G' *ᵥ t) ≤ (10 / 9 * R * h ^ 2) ^ 2 * ∑ j, ‖t j‖ ^ 2 := by
    intro t
    have h8 := Matrix.l2_opNorm_mulVec G' (WithLp.toLp 2 t)
    have h9 := h8.trans (mul_le_mul_of_nonneg_right (hopn' G' hGH) (norm_nonneg _))
    have h10 := pow_le_pow_left₀ (norm_nonneg _) h9 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h10
    rw [sum_nsq]
    exact h10
  have hvall : ∑ j, ‖v j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3 := by
    refine (sum_adjoint_le G' u₀ hr0.le (by positivity) (by positivity) htest hfib hall).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le 3)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h8 : 0 ≤ R ^ 4 * h ^ 6 := by positivity
    calc 2 * R ^ 2 * h ^ 2 * (10 / 9 * R * h ^ 2) ^ 2 = 200 / 81 * (R ^ 4 * h ^ 6) := by ring
      _ ≤ 4 * (R ^ 4 * h ^ 6) := mul_le_mul_of_nonneg_right (by norm_num) h8
      _ = (2 * R ^ 2 * h ^ 3) ^ 2 := by ring
  have hvfib : ∀ y, nsq y v ≤ υ * h * r ^ 3 := by
    intro y
    refine nsq_adjoint_le G' u₀ hr0.le (mul_nonneg hυ0.le hh0.le) htest y fun φ hφ => ?_
    have h8 := hFP G' (hmem G' hGH) y φ hφ
    simpa only [columnWeight_eq_nsq] using h8
  -- the bracket
  obtain ⟨hinpK, -, hinpH⟩ := Hinp n Λ hΛ c hc hdeg M hM s hs0 hs1 E η hE hη0 hη1 (hhpos s h6 h7)
  have hhn : h ≤ n := hevo.2.2.2.2.1
  obtain ⟨hunit, hbound, -⟩ := hinpH H' g hH hbr1 ε₂ hε₂ (hε₂'.trans (min_le_left _ _)) hevo.2.2.1 hevo.2.2.2.1
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := hh0.trans_le hhn
    exact_mod_cast this
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S s G (direction S ι) with hV
  set W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => ori (V ι) with hW
  set q : Λ → ℝ := S *ᵥ p with hq
  have h8 := (Hbr cstar hcs hcs' n Λ hn1 hΛ c hc hdeg M hM s G hs0 hs1 hunit hbound).1 (fun _ => 1)
    ⟨fun _ => one_pos, rfl⟩ 0 Finset.univ
  have hdisp : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ => 1) 0 Z = Z := fun Z =>
    displace_zero _ rfl Z
  have h9 := h8.1
  simp only [hdisp, one_pow, inv_one, mul_one] at h9
  have hWV : (∀ ι, W ι = V ι) ∨ ∀ ι, W ι = (V ι)ᴴ := by
    cases adj
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl
  have hbrk : ∀ f : Λ × Fin M → ℂ, ∑ ι, ‖f ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 ≤ CB / M * ∑ j, q j.1 * ‖f j‖ ^ 2 :=
    fun f => dot_bracket S V W u₀ CB h9 hWV f
  -- the weights `q = S p`
  have hSsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hq0 : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hSnn y x) (hp0 x)
  have hqsum : ∑ y, q y = ∑ x, p x := by
    simp only [hq, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    simp only [hSsymm _ x, hSrow, one_mul]
  have hnorm : ∀ c' : Λ → ℝ, ‖WithLp.toLp 2 (fun x => (c' x : ℂ))‖ = √(∑ x, c' x ^ 2) := by
    intro c'
    rw [EuclideanSpace.norm_eq]
    simp [Complex.norm_real]
  have hq2 : √(∑ x, q x ^ 2) ≤ √(∑ x, p x ^ 2) := by
    have h8 := Matrix.l2_opNorm_mulVec (cplx S) (WithLp.toLp 2 (fun x => (p x : ℂ)))
    have h9 : cplx S *ᵥ (fun x => (p x : ℂ)) = fun x => (q x : ℂ) := by
      funext y
      simp only [hq, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have h10 := h8.trans (mul_le_mul_of_nonneg_right
      (QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsymm hSnn hSrow) (norm_nonneg _))
    rw [one_mul] at h10
    change ‖WithLp.toLp 2 (cplx S *ᵥ fun x => (p x : ℂ))‖ ≤ _ at h10
    rwa [h9, hnorm, hnorm] at h10
  have hpr : √(∑ x, p x ^ 2) ≤ r := (Real.sqrt_le_sqrt htest).trans_eq (Real.sqrt_sq hr0.le)
  -- the walk bound
  set X' : Λ → Λ → ℝ := fun x y => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G' (x, a) (y, b)‖ ^ 2 with hX'
  have hwalk : ∑ x, p x * ∑ y, q y * X' x y ≤ CI * √h * (∑ x, p x) * r + ε₂ * h ^ 2 * r ^ 2 :=
    walk_term S hSsymm hSnn hSrow G G' hGH (walkKernel S s m (starRingEnd ℂ m)) p hp0 hr0.le hCI.le hε₂.le htest
      (fun y => (hinpK hhn y).1) hevo.2.2.2.2.2
  -- the derivatives
  set Φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun Z => ∑ x, M3.columnWeight (Matrix.of Z) x₀ ψ x ^ 2 with hΦ
  have hΦq : Φ = sumQuartic (fun x => colMap x₀ x ψ) := by
    funext Z
    simp only [hΦ, sumQuartic, columnWeight_eq_norm_sq]
  have hDΦ : ∀ N : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      DΦ (Matrix.of.symm N) = 4 * (star (uOne u₀) ⬝ᵥ (N *ᵥ u)).re := by
    intro N
    change fderiv ℝ Φ (Matrix.of.symm G') (Matrix.of.symm N) = _
    rw [hΦq, fderiv_sumQuartic, sum_inner_eq]
    rfl
  have hvpair : ∀ y : Λ × Fin M → ℂ, star (uOne u₀) ⬝ᵥ (G' *ᵥ y) = star v ⬝ᵥ y := by
    intro y
    rw [hv, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  have hNf : ∀ ι, Nf ι = -(G' * W ι * G') := by
    intro ι
    change ori (-(G * V ι * G)) = -(ori G * ori (V ι) * ori G)
    cases adj
    · rfl
    · change (-(G * V ι * G))ᴴ = -(Gᴴ * (V ι)ᴴ * Gᴴ)
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hNu : ∀ ι, Nf ι *ᵥ u = -(G' *ᵥ (W ι *ᵥ u₀)) := by
    intro ι
    rw [hNf, Matrix.neg_mulVec, hu₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- the linear term
  have hlin : DΦ (Matrix.of.symm Df) ≤ 8 * CD * R ^ 155 * √υ * h ^ 2 * r ^ 2 := by
    set Υ := M3.upsilonOn S s G Finset.univ with hΥd
    have hDf : Df = G' * ori Υ * G' := by
      have h8 : resolventDrift S s G = G * Υ * G := by rw [resolventDrift, sum_upsilon]
      change ori (resolventDrift S s G) = ori G * ori Υ * ori G
      rw [h8]
      cases adj
      · rfl
      · change (G * Υ * G)ᴴ = Gᴴ * Υᴴ * Gᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hΥ' : ‖ori Υ‖ ≤ CD * R ^ 150 * υ := by
      cases adj
      · exact hΥ
      · change ‖Υᴴ‖ ≤ _
        rwa [Matrix.l2_opNorm_conjTranspose]
    have hDfu : Df *ᵥ u = G' *ᵥ (ori Υ *ᵥ u₀) := by
      rw [hDf, hu₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hDΦ, hDfu, hvpair]
    have hu0 : ∑ j, ‖u₀ j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 2 := by
      rw [← sum_nsq]
      exact hsum2
    exact linear_term (ori Υ) v u₀ hR1 hh0 hr0 hυ0 hCD hΥ' hυr hvall hu0
  -- the quadratic terms
  have hquad : (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G') (Matrix.of.symm (Nf ι))
      (Matrix.of.symm (Nf ι)) ≤ 6 * CB * (CI * √h * (∑ x, p x) * r + ε₂ * h ^ 2 * r ^ 2) := by
    rw [hΦq]
    refine quad_term x₀ ψ (Matrix.of.symm G') (fun ι => Matrix.of.symm (Nf ι)) p q G' W u₀ CB _ hCB.le hp0
      (fun _ => rfl) (fun ι x => ?_) hbrk hwalk
    change nsq x (Nf ι *ᵥ u) = _
    rw [hNu]
    simp [nsq]
  -- the martingale
  have hmart : itoBracket ≤ 32 * CB * R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4 := by
    refine mart_term (fun ι => DΦ (Matrix.of.symm (Nf ι))) W u₀ v q hq0 hR0 hh0 hr0 hυ0 hCB.le (fun ι => ?_) hbrk
      (hq2.trans hpr) hvall hvfib
    rw [hDΦ, hNu, ← Matrix.mulVec_neg, hvpair, dotProduct_neg, Complex.neg_re]
  -- conclusion
  have hsqrtυ : υ ^ (1 / 2 : ℝ) = √υ := (Real.sqrt_eq_rpow υ).symm
  refine ⟨?_, hΞpos, ?_, ?_, ?_⟩
  · change ContDiffAt ℝ 2 Φ (Matrix.of.symm G')
    rw [hΦq]
    exact (contDiff_sumQuartic _).contDiffAt
  · intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hrates := hrat cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE
      hη0 hη1 s₀ sIn sFin s h1 h2 h3 h4 h5 h6 h7 H₀ H' g₀ g hH0 hH hbr0 hbr1 cont J fc qmax hlen hcont hjump t₁ t₂ ht₁
      ht₁₂ ht₂
    have ht₁' : t₁ ≤ sFin := ht₁₂.trans ht₂
    have ht₂' : sIn ≤ t₂ := ht₁.trans ht₁₂
    have hint : IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ :=
      height_integrable _ ht₁₂ fun t ht => hhpos t (ht₁.trans ht.1) (ht.2.trans ht₂)
    refine ⟨hint, ?_⟩
    cases cont
    · have h8 := hrates.1
      have hlog : ∀ t, sIn ≤ t → t ≤ sFin → Real.log (Ξ t) = Real.log (L ^ (-(8 / 100 : ℝ))) + 2 * Real.log (hf t) := by
        intro t ht ht'
        change Real.log (L ^ (-(8 / 100 : ℝ)) * hf t ^ 2) = _
        rw [Real.log_mul (Real.rpow_pos_of_pos hL0 _).ne' (pow_pos (hfpos t ht ht') 2).ne', Real.log_pow]
        norm_num
      rw [hlog t₂ ht₂' ht₂, hlog t₁ ht₁ ht₁', add_sub_add_left_eq_sub, ← mul_sub, h8,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht₁₂ hint ?_ fun t _ => ?_
      · refine (hint.const_mul (8 / 3)).congr fun t _ => ?_
        ring
      · have h9 := sq_nonneg (hf t)
        linarith only [h9]
    · have h8 := ((hrates.2.2.1 rfl none (Or.inl rfl) Cd (hcont rfl).2.2.2.2.2.2.1).1).2
      have hlog : ∀ t, sIn ≤ t → t ≤ sFin → Real.log (Ξ t) = Real.log (hdf t) + Real.log (U x₀ ψ ^ 2) := by
        intro t ht ht'
        change Real.log (hdf t * U x₀ ψ ^ 2) = _
        rw [Real.log_mul (hfam t ht ht' rfl).ne' (pow_pos hU0 2).ne']
      rw [hlog t₂ ht₂' ht₂, hlog t₁ ht₁ ht₁', add_sub_add_right_eq_sub]
      exact h8
  · change (DΦ (Matrix.of.symm Df) + (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G') (Matrix.of.symm (Nf ι))
      (Matrix.of.symm (Nf ι))) / Ξ s ≤ _
    rw [div_le_iff₀ hw0, ← hr2, hsqrtυ]
    have hsum0 : 0 ≤ ∑ x, p x := Finset.sum_nonneg fun x _ => hp0 x
    set Y := R ^ 155 * √υ * h ^ 2 with hY
    have hY0 : 0 ≤ Y := by positivity
    have hεh : 0 ≤ ε₂ * h ^ 2 := by positivity
    have hC6 : 6 * CB ≤ C := by linarith only [hC, hB1, hP1, hCD]
    have hmid : ∀ T : ℝ, 0 ≤ T → √h * (∑ x, p x) ≤ T * r →
        DΦ (Matrix.of.symm Df) + (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G') (Matrix.of.symm (Nf ι))
          (Matrix.of.symm (Nf ι)) ≤ (8 * CD * Y + 6 * CB * CI * T + 6 * CB * (ε₂ * h ^ 2)) * r ^ 2 :=
      fun T _ hT => mid_term hr0.le hCI.le hCB.le (hlin.trans_eq (by rw [hY]; ring)) hquad hT
    have hCε : 6 * CB * (ε₂ * h ^ 2) ≤ C * (ε₂ * h ^ 2) := mul_le_mul_of_nonneg_right hC6 hεh
    split_ifs with hct
    · set τ : ℝ := hd / h with hτ
      have hdpos : 0 < hd := hfam s h6 h7 hct
      have hτ0 : 0 < τ := div_pos hdpos hh0
      set T := CW * (1 + Cw) * τ ^ (-(2 / 5 : ℝ)) * h ^ 2 with hT
      have hτp : 0 ≤ τ ^ (-(2 / 5 : ℝ)) := (Real.rpow_pos_of_pos hτ0 _).le
      have hCw0 : 0 ≤ 1 + Cw := by linarith
      have hT0 : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg hCW.le hCw0) hτp) (sq_nonneg _)
      have hbox := hPP hct
      have h12 : ∑ x, p x ≤ CW * (1 + Cw) * τ ^ (1 / 10 : ℝ) * h ^ 2 * U x₀ ψ := by
        obtain ⟨⟨-, cw, -, hemp⟩, -⟩ := hbox
        have h13 := (hwardall G' (hmem G' hGH) x₀ ψ hψ).2.2 hct Cw hCw htests
          fun Q hQ hQs => (hemp.2.2.2 Q hQ hQs).1
        simpa only [hpc] using h13
      have hrU : r = √hd * U x₀ ψ := by
        have h14 : Ξ s = hd * U x₀ ψ ^ 2 := by
          change (if cont then M4.wCont (hdf s) (U x₀ ψ) else M4.wJump L (hf s)) = _
          rw [ite_eq_left hct]
          rfl
        rw [hr, h14, Real.sqrt_mul hdpos.le, Real.sqrt_sq hU0.le]
      have hTr : √h * (∑ x, p x) ≤ T * r := middle_cont hh0 hdpos hrU h12
      refine (hmid T hT0 hTr).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h17 : (8 * CD) * Y ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith only [hC, hP1, hCD]) hY0
      have h18 : 6 * CB * CI * T ≤ C * (1 + Cw) * τ ^ (-(2 / 5 : ℝ)) * h ^ 2 := by
        have h19 : 6 * (CB * CI * CW) ≤ C := by linarith only [hC, hBI, hP1, hCD]
        have h20 : 0 ≤ (1 + Cw) * τ ^ (-(2 / 5 : ℝ)) * h ^ 2 := mul_nonneg (mul_nonneg hCw0 hτp) (sq_nonneg _)
        have h21 := mul_le_mul_of_nonneg_right h19 h20
        calc 6 * CB * CI * T = 6 * (CB * CI * CW) * ((1 + Cw) * τ ^ (-(2 / 5 : ℝ)) * h ^ 2) := by rw [hT]; ring
          _ ≤ C * ((1 + Cw) * τ ^ (-(2 / 5 : ℝ)) * h ^ 2) := h21
          _ = _ := by ring
      have h22 : C * R ^ 155 * √υ * h ^ 2 = C * Y := by rw [hY]; ring
      have h23 : C * ε₂ * h ^ 2 = C * (ε₂ * h ^ 2) := by ring
      rw [h22, h23]
      linarith only [h17, h18, hCε]
    · have hct' : cont = false := by simpa using hct
      set T := 4 * Y with hT
      have hT0 : 0 ≤ T := by positivity
      have hrL : r = L ^ (-(4 / 100 : ℝ)) * h := by
        have h14 : Ξ s = (L ^ (-(4 / 100 : ℝ)) * h) ^ 2 := by
          change (if cont then M4.wCont (hdf s) (U x₀ ψ) else M4.wJump L h) = _
          rw [ite_eq_right hct, M4.wJump, mul_pow, ← Real.rpow_mul_natCast hL0.le]
          norm_num
        rw [hr, h14, Real.sqrt_sq (mul_nonneg (Real.rpow_pos_of_pos hL0 _).le hh0.le)]
      have hυL : √υ = L ^ (-(2 / 100 : ℝ)) := by
        have h15 : υ = L ^ (-(4 / 100 : ℝ)) := by
          change (if cont then M4.upsilonCont R hd h else M4.upsilonJump L) = _
          rw [ite_eq_right hct]
          rfl
        rw [h15, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        norm_num
      have hTr : √h * (∑ x, p x) ≤ T * r := by
        have h30 : T * r = 4 * (R ^ 155 * L ^ (-(2 / 100 : ℝ)) * h ^ 2) * (L ^ (-(4 / 100 : ℝ)) * h) := by
          rw [hT, hY, hυL, hrL]
        rw [h30]
        exact middle_jump hL1 hR1 hh0 hhL hsum2
      refine (hmid T hT0 hTr).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h28 : (8 * CD + 24 * (CB * CI)) * Y ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith only [hC, hBI', hP1, hCD]) hY0
      have h29 : 6 * CB * CI * T = 24 * (CB * CI) * Y := by rw [hT]; ring
      have h22 : C * R ^ 155 * √υ * h ^ 2 = C * Y := by rw [hY]; ring
      have h23 : C * ε₂ * h ^ 2 = C * (ε₂ * h ^ 2) := by ring
      rw [h22, h23, h29]
      linarith only [h28, hCε]
  · rw [div_le_iff₀ (pow_pos hw0 2), ← hr2, hsqrtυ]
    refine hmart.trans ?_
    have h8 : 32 * CB ≤ C := by linarith only [hC, hB1, hCD]
    have h9 : 0 ≤ R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4 := by positivity
    have h10 := mul_le_mul_of_nonneg_right h8 h9
    calc 32 * CB * R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4 = 32 * CB * (R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4) := by ring
      _ ≤ C * (R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4) := h10
      _ = C * R * (M : ℝ)⁻¹ * √υ * h ^ 2 * (r ^ 2) ^ 2 := by ring

end QD.Fourth
