module

public import QD.Lib.Approx
public import QD.Lib.MatrixBasics
public import QD.Lib.TransformLine

/-!
# Library: Localization of the derivatives of the centred matrices (Lemma 7.10, Step 3)

Every differentiated term, including the products of first derivatives, retains both restrictions near the
root. The factors at the point have band approximations; the differentiated `v` and `𝒴` are localized.

Moved unchanged from `Proofs/M2Locality/Centred.lean` (Lemma 7.10; also used for `M3LocderivClaim`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Locality

open QD.Lib.Approx QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {x0 : Λ} {W δ V d : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ} {Q T Y Wi h h' : Matrix Λ Λ ℂ}
  {κ α : ℂ} {τ : ℝ} {q q' : Λ → ℂ}

/-- The factors at the point `(v, 𝒴)`: the walk, the grid average, the transform and the continuation. -/
structure Fac (W δ V d : ℝ) (u : ℕ) (S : Matrix Λ Λ ℝ) (Q T Y : Matrix Λ Λ ℂ) (κ α : ℂ) (τ : ℝ) : Prop where
  hW : 2 ≤ W
  hδ : 0 ≤ δ
  hV : 1 ≤ V
  hd : 0 ≤ d
  hdV : d ≤ V
  hu : 3 ≤ u
  Ssymm : (cplx S)ᵀ = cplx S
  Snorm : ‖cplx S‖ ≤ 1
  Srange : Rng id 1 (cplx S)
  Qrange : Rng id d Q
  Qnorm : ‖Q‖ ≤ 1
  Qsymm : Qᵀ = Q
  Trange : Rng id d T
  Tnorm : ‖T‖ ≤ W ^ u
  Yap : Ap W δ opn (Rng id (3 * V)) (10 * u) Y
  κn : ‖κ‖ ≤ W ^ u
  αn : ‖α‖ ≤ W ^ u
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1

/-- Localized derivatives of `v` and of `𝒴`. -/
structure Coef (W δ V : ℝ) (u : ℕ) (x0 : Λ) (q : Λ → ℂ) (h : Matrix Λ Λ ℂ) : Prop where
  v : Ap W δ l2S (VSupp x0 (12 * V)) (50 * u) q
  y : Ap W δ opn (Supp id x0 (12 * V)) (80 * u) h

/-- The derivative `κ diag(q) 𝒬` of the transform. -/
def tq (κ : ℂ) (Q : Matrix Λ Λ ℂ) (q : Λ → ℂ) : Matrix Λ Λ ℂ :=
  κ • (Matrix.diagonal q * Q)

lemma ap_transpose {P : Matrix Λ Λ ℂ → Prop} {N : ℕ} {Z : Matrix Λ Λ ℂ} (hZ : Ap W δ opn P N Z) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hP : ∀ a, P a → P aᵀ) : Ap W δ opn P N Zᵀ := by
  refine hZ.map (L := fun a => aᵀ) (m := 0) hW (fun a b => Matrix.transpose_sub a b) (fun a => ?_) hP (by omega) hδ
  rw [pow_zero, one_mul]
  exact QD.Lib.MatrixBasics.norm_transpose_le_self a

lemma Fac.ap_T (F : Fac W δ V d u S Q T Y κ α τ) : Ap W δ opn (Rng id d) u T :=
  Ap.exact F.hW F.hδ F.Trange F.Tnorm

lemma Fac.ap_S (F : Fac W δ V d u S Q T Y κ α τ) : Ap W δ opn (Rng id 1) 0 (cplx S) :=
  Ap.exact F.hW F.hδ F.Srange (by rw [pow_zero]; exact F.Snorm)

lemma Fac.ap_Q (F : Fac W δ V d u S Q T Y κ α τ) : Ap W δ opn (Rng id d) 0 Q :=
  Ap.exact F.hW F.hδ F.Qrange (by rw [pow_zero]; exact F.Qnorm)

lemma Fac.norm_tau (F : Fac W δ V d u S Q T Y κ α τ) : ‖(τ : ℂ)‖ ≤ W ^ 0 :=
  norm_coe_le_pow F.hW F.τ0 F.τ1

lemma Fac.ap_one (F : Fac W δ V d u S Q T Y κ α τ) {w : ℝ} (hw : 0 ≤ w) :
    Ap W δ opn (Rng id w) 0 (1 : Matrix Λ Λ ℂ) :=
  QD.Lib.Approx.ap_one F.hW F.hδ hw

/-- The factor `𝒮 = 1 + S(T - 1)`. -/
lemma Fac.ap_U (F : Fac W δ V d u S Q T Y κ α τ) : Ap W δ opn (Rng id (2 * V)) (3 * u) (1 + cplx S * (T - 1)) := by
  have hu := F.hu
  have hV := F.hV
  have hd := F.hd
  have h1 := F.ap_T.sub (F.ap_one hd) (M := u + 1) F.hW F.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega)
    (by omega)
  have h2 := ap_band_mul (v := 2 * V) (M := u + 3) F.ap_S h1 F.hW F.hδ (by linarith [F.hdV]) (by omega)
  exact (F.ap_one (w := 2 * V) (by linarith)).add h2 F.hW F.hδ (fun _ _ => Rng.add) (by omega) (by omega)

/-- The factor `1 - τ 𝒴 S`. -/
lemma Fac.ap_B (F : Fac W δ V d u S Q T Y κ α τ) :
    Ap W δ opn (Rng id (4 * V)) (12 * u) (1 - (τ : ℂ) • (Y * cplx S)) := by
  have hu := F.hu
  have hV := F.hV
  have h1 := ap_band_mul (v := 4 * V) (M := 11 * u) F.Yap F.ap_S F.hW F.hδ (by linarith) (by omega)
  have h2 := ap_csmul (M := 11 * u) h1 F.hW F.hδ opn_smul (c := (τ : ℂ)) (k := 0) F.norm_tau (fun _ => Rng.smul _)
    (by omega)
  exact (F.ap_one (w := 4 * V) (by linarith)).sub h2 F.hW F.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega)
    (by omega)

lemma Fac.ap_tq (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (13 * V)) (52 * u) (tq κ Q q) := by
  have hu := F.hu
  have hV := F.hV
  have h1 := ap_diagonal (K := 50 * u) C.v F.hW F.hδ le_rfl
  have h2 := ap_sand (E := 13 * V) (M := 51 * u) (F.ap_one le_rfl) h1 F.ap_Q F.hW F.hδ (by linarith)
    (by linarith [F.hdV]) (by omega)
  rw [Matrix.one_mul] at h2
  exact ap_csmul (M := 52 * u) h2 F.hW F.hδ opn_smul F.κn (fun _ => Supp.smul _) (by omega)

/-- The subtracted diagonal: its derivative is the diagonal of an average of the derivative of `v`. -/
lemma Fac.ap_dg (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (13 * V)) (54 * u) (α • Matrix.diagonal ((tq κ Q q)ᵀ *ᵥ fun _ => 1)) := by
  have hu := F.hu
  have hV := F.hV
  have e : (tq κ Q q)ᵀ *ᵥ (fun _ => 1) = κ • (Q *ᵥ q) := by
    have h1 : Matrix.diagonal q *ᵥ (fun _ => (1 : ℂ)) = q := by
      funext x
      rw [Matrix.mulVec_diagonal, mul_one]
    rw [tq, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose, F.Qsymm, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, h1]
  have h2 := ap_mulVec (E := 13 * V) (K := 51 * u) F.ap_Q C.v F.hW F.hδ (by linarith [F.hdV]) (by omega)
  have h3 := ap_diagonal (K := 51 * u) h2 F.hW F.hδ le_rfl
  have h4 := ap_csmul (M := 52 * u) h3 F.hW F.hδ opn_smul F.κn (fun _ => Supp.smul _) (by omega)
  rw [e, Matrix.diagonal_smul]
  exact ap_csmul (M := 54 * u) h4 F.hW F.hδ opn_smul F.αn (fun _ => Supp.smul _) (by omega)

lemma Fac.ap_uq (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (14 * V)) (54 * u) (cplx S * tq κ Q q) := by
  have hu := F.hu
  have hV := F.hV
  have h1 := ap_sand (E := 14 * V) (M := 54 * u) F.ap_S (F.ap_tq C) (F.ap_one le_rfl) F.hW F.hδ (by linarith)
    (by linarith) (by omega)
  rwa [Matrix.mul_one] at h1

lemma Fac.ap_bq (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (13 * V)) (82 * u) ((τ : ℂ) • (h * cplx S)) := by
  have hu := F.hu
  have hV := F.hV
  have h1 := ap_sand (E := 13 * V) (M := 81 * u) (F.ap_one le_rfl) C.y F.ap_S F.hW F.hδ (by linarith) (by linarith)
    (by omega)
  rw [Matrix.one_mul] at h1
  exact ap_csmul (M := 82 * u) h1 F.hW F.hδ opn_smul (c := (τ : ℂ)) (k := 0) F.norm_tau (fun _ => Supp.smul _)
    (by omega)

/-- `DC°[q]` is localized. -/
lemma Fac.ap_circ1 (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (19 * V)) (100 * u) (circ1 α (1 + cplx S * (T - 1)) (1 - (τ : ℂ) • (Y * cplx S)) T
      (cplx S * tq κ Q q) ((τ : ℂ) • (h * cplx S)) (tq κ Q q)) := by
  have hu := F.hu
  have hV := F.hV
  have hdV := F.hdV
  have hW := F.hW
  have hδ := F.hδ
  have hUt := ap_transpose F.ap_U hW hδ fun _ => Rng.transpose
  have hUqt := ap_transpose (F.ap_uq C) hW hδ fun _ => Supp.transpose
  have hBT := ap_band_mul (v := 5 * V) (M := 14 * u) F.ap_B F.ap_T hW hδ (by linarith) (by omega)
  have t1 := ap_sand (E := 19 * V) (M := 69 * u) (F.ap_one le_rfl) hUqt hBT hW hδ (by linarith) (by linarith)
    (by omega)
  have t2 := ap_sand (E := 19 * V) (M := 87 * u) hUt (F.ap_bq C) F.ap_T hW hδ (by linarith) (by linarith) (by omega)
  have hUB := ap_band_mul (v := 6 * V) (M := 16 * u) hUt F.ap_B hW hδ (by linarith) (by omega)
  have t3 := ap_sand (E := 19 * V) (M := 69 * u) hUB (F.ap_tq C) (F.ap_one le_rfl) hW hδ (by linarith) (by linarith)
    (by omega)
  rw [Matrix.one_mul, ← Matrix.mul_assoc] at t1
  rw [Matrix.mul_one] at t3
  have t4 : Ap W δ opn (Supp id x0 (19 * V)) (54 * u) (α • Matrix.diagonal ((tq κ Q q)ᵀ *ᵥ fun _ => 1)) :=
    (F.ap_dg C).imp fun _ hz => hz.mono (by linarith)
  have s1 := t1.sub t2 (M := 88 * u) hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  have s2 := s1.add t3 (M := 89 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  exact s2.sub t4 (M := 100 * u) hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)

/-- Half of `D²C°[q, q]` is localized. -/
lemma Fac.ap_circ2 (F : Fac W δ V d u S Q T Y κ α τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (19 * V)) (160 * u) (circ2 (1 + cplx S * (T - 1)) (1 - (τ : ℂ) • (Y * cplx S)) T
      (cplx S * tq κ Q q) ((τ : ℂ) • (h * cplx S)) (tq κ Q q)) := by
  have hu := F.hu
  have hV := F.hV
  have hdV := F.hdV
  have hW := F.hW
  have hδ := F.hδ
  have hUt := ap_transpose F.ap_U hW hδ fun _ => Rng.transpose
  have hUqt : Ap W δ opn (Supp id x0 (19 * V)) (54 * u) (cplx S * tq κ Q q)ᵀ :=
    (ap_transpose (F.ap_uq C) hW hδ fun _ => Supp.transpose).imp fun _ hz => hz.mono (by linarith)
  have htq : Ap W δ opn (Supp id x0 (19 * V)) (52 * u) (tq κ Q q) := (F.ap_tq C).imp fun _ hz => hz.mono (by linarith)
  have a1 := ap_mid (M := 120 * u) hUqt F.ap_B.le htq hW hδ (by omega)
  have hBT := ap_sand (E := 19 * V) (M := 85 * u) (F.ap_one le_rfl) (F.ap_bq C) F.ap_T hW hδ (by linarith)
    (by linarith) (by omega)
  rw [Matrix.one_mul] at hBT
  have a2 := ap_mid (M := 141 * u) (Na := 0) hUqt (F.ap_one (w := 0) le_rfl).le hBT hW hδ (by omega)
  rw [Matrix.mul_one, ← Matrix.mul_assoc] at a2
  have hUB := ap_sand (E := 19 * V) (M := 87 * u) hUt (F.ap_bq C) (F.ap_one le_rfl) hW hδ (by linarith)
    (by linarith) (by omega)
  rw [Matrix.mul_one] at hUB
  have a3 := ap_mid (M := 142 * u) (Na := 0) hUB (F.ap_one (w := 0) le_rfl).le htq hW hδ (by omega)
  rw [Matrix.mul_one] at a3
  have s1 := a1.sub a2 (M := 143 * u) hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  exact s1.sub a3 (M := 160 * u) hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)

/-! ### The transfer -/

/-- The approximations of the transfer matrix from that of the inverse `Wi = (1 + τ 𝒴 (1 - S))⁻¹`. -/
structure Trans (W δ V : ℝ) (u : ℕ) (S : Matrix Λ Λ ℝ) (Y Wi : Matrix Λ Λ ℂ) (τ : ℝ) : Prop where
  Wap : Ap W δ opn (Rng id (4 * V)) (16 * u) Wi

lemma Fac.ap_oneSubS (F : Fac W δ V d u S Q T Y κ α τ) : Ap W δ opn (Rng id 1) u (1 - cplx S) := by
  have hu := F.hu
  exact (F.ap_one zero_le_one).sub F.ap_S F.hW F.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega) (by omega)

lemma Fac.ap_WY (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) :
    Ap W δ opn (Rng id (7 * V)) (27 * u) (Wi * ((τ : ℂ) • Y)) := by
  have hu := F.hu
  have h1 := ap_csmul (M := 10 * u) F.Yap F.hW F.hδ opn_smul (c := (τ : ℂ)) (k := 0) F.norm_tau (fun _ => Rng.smul _)
    (by omega)
  exact ap_band_mul (v := 7 * V) (M := 27 * u) R.Wap h1 F.hW F.hδ (by linarith) (by omega)

lemma Fac.ap_F (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) :
    Ap W δ opn (Rng id (7 * V)) (30 * u) (1 - Wi * ((τ : ℂ) • Y)) := by
  have hu := F.hu
  have hV := F.hV
  exact (F.ap_one (w := 7 * V) (by linarith)).sub (F.ap_WY R) F.hW F.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg)
    (by omega) (by omega)

/-- The first derivative of the transfer matrix is localized. -/
lemma Fac.ap_F1 (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (20 * V)) (130 * u)
      (-(Wi * ((τ : ℂ) • h) * (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y))))) := by
  have hu := F.hu
  have hV := F.hV
  have hW := F.hW
  have hδ := F.hδ
  have h1 := ap_band_mul (v := 8 * V) (M := 29 * u) F.ap_oneSubS (F.ap_WY R) hW hδ (by linarith) (by omega)
  have hE := (F.ap_one (w := 8 * V) (by linarith)).sub h1 (M := 30 * u) hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg)
    (by omega) (by omega)
  have hh := ap_csmul (M := 80 * u) C.y hW hδ opn_smul (c := (τ : ℂ)) (k := 0) F.norm_tau (fun _ => Supp.smul _)
    (by omega)
  exact (ap_sand (E := 20 * V) (M := 130 * u) R.Wap hh hE hW hδ (by linarith) (by linarith) (by omega)).neg
    fun _ => Supp.neg

/-- The second derivative of the transfer matrix is localized. -/
lemma Fac.ap_F2 (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (20 * V)) (240 * u)
      ((2 : ℝ) • (Wi * ((τ : ℂ) • h) * ((1 - cplx S) * Wi) * ((τ : ℂ) • h) *
        (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y))))) := by
  have hu := F.hu
  have hV := F.hV
  have hW := F.hW
  have hδ := F.hδ
  have hh := ap_csmul (M := 80 * u) C.y hW hδ opn_smul (c := (τ : ℂ)) (k := 0) F.norm_tau (fun _ => Supp.smul _)
    (by omega)
  have hWh := ap_sand (E := 20 * V) (M := 99 * u) R.Wap hh (F.ap_one le_rfl) hW hδ (by linarith) (by linarith)
    (by omega)
  rw [Matrix.mul_one] at hWh
  have h1 := ap_mid (M := 235 * u) (Na := u) hWh F.ap_oneSubS.le (F.ap_F1 R C) hW hδ (by omega)
  have h2 := h1.neg fun _ => Supp.neg
  have h3 := h2.add h2 (M := 240 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have e : (2 : ℝ) • (Wi * ((τ : ℂ) • h) * ((1 - cplx S) * Wi) * ((τ : ℂ) • h) *
        (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y)))) =
      -(Wi * ((τ : ℂ) • h) * (1 - cplx S) *
          (-(Wi * ((τ : ℂ) • h) * (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y)))))) +
        -(Wi * ((τ : ℂ) • h) * (1 - cplx S) *
          (-(Wi * ((τ : ℂ) • h) * (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y)))))) := by
    rw [two_smul]
    simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [e]
  exact h3

/-- `D𝒞[q]` minus the derivative of the subtracted diagonal is localized. -/
lemma Fac.ap_comp1 (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (21 * V)) (140 * u)
      (comp1 T (1 - Wi * ((τ : ℂ) • Y)) (tq κ Q q)
          (-(Wi * ((τ : ℂ) • h) * (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y))))) -
        α • Matrix.diagonal ((tq κ Q q)ᵀ *ᵥ fun _ => 1)) := by
  have hu := F.hu
  have hV := F.hV
  have hdV := F.hdV
  have hW := F.hW
  have hδ := F.hδ
  have hTt := ap_transpose F.ap_T hW hδ fun _ => Rng.transpose
  have htqt := ap_transpose (F.ap_tq C) hW hδ fun _ => Supp.transpose
  have hFT := ap_band_mul (v := 8 * V) (M := 32 * u) (F.ap_F R) F.ap_T hW hδ (by linarith) (by omega)
  have t1 := ap_sand (E := 21 * V) (M := 87 * u) (F.ap_one le_rfl) htqt hFT hW hδ (by linarith) (by linarith)
    (by omega)
  rw [Matrix.one_mul, ← Matrix.mul_assoc] at t1
  have t2 := ap_sand (E := 21 * V) (M := 134 * u) hTt (F.ap_F1 R C) F.ap_T hW hδ (by linarith) (by linarith) (by omega)
  have hTF := ap_band_mul (v := 8 * V) (M := 32 * u) hTt (F.ap_F R) hW hδ (by linarith) (by omega)
  have t3 := ap_sand (E := 21 * V) (M := 87 * u) hTF (F.ap_tq C) (F.ap_one le_rfl) hW hδ (by linarith) (by linarith)
    (by omega)
  rw [Matrix.mul_one] at t3
  have t4 : Ap W δ opn (Supp id x0 (21 * V)) (54 * u) (α • Matrix.diagonal ((tq κ Q q)ᵀ *ᵥ fun _ => 1)) :=
    (F.ap_dg C).imp fun _ hz => hz.mono (by linarith)
  have s1 := t1.add t2 (M := 135 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have s2 := s1.add t3 (M := 136 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  exact s2.sub t4 (M := 140 * u) hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)

/-- `D²𝒞[q, q]` is localized. -/
lemma Fac.ap_comp2 (F : Fac W δ V d u S Q T Y κ α τ) (R : Trans W δ V u S Y Wi τ) (C : Coef W δ V u x0 q h) :
    Ap W δ opn (Supp id x0 (21 * V)) (250 * u)
      (comp2 T (1 - Wi * ((τ : ℂ) • Y)) (tq κ Q q)
        (-(Wi * ((τ : ℂ) • h) * (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y)))))
        ((2 : ℝ) • (Wi * ((τ : ℂ) • h) * ((1 - cplx S) * Wi) * ((τ : ℂ) • h) *
          (1 - (1 - cplx S) * (Wi * ((τ : ℂ) • Y)))))) := by
  have hu := F.hu
  have hV := F.hV
  have hdV := F.hdV
  have hW := F.hW
  have hδ := F.hδ
  have hTt := ap_transpose F.ap_T hW hδ fun _ => Rng.transpose
  have htq : Ap W δ opn (Supp id x0 (21 * V)) (52 * u) (tq κ Q q) := (F.ap_tq C).imp fun _ hz => hz.mono (by linarith)
  have htqt := ap_transpose htq hW hδ fun _ => Supp.transpose
  have hF1T := ap_sand (E := 21 * V) (M := 133 * u) (F.ap_one le_rfl) (F.ap_F1 R C) F.ap_T hW hδ (by linarith)
    (by linarith) (by omega)
  rw [Matrix.one_mul] at hF1T
  have d1 := ap_mid (M := 188 * u) (Na := 0) htqt (F.ap_one (w := 0) le_rfl).le hF1T hW hδ (by omega)
  rw [Matrix.mul_one, ← Matrix.mul_assoc] at d1
  have d2 := ap_mid (M := 188 * u) htqt (F.ap_F R).le htq hW hδ (by omega)
  have hTF1 := ap_sand (E := 21 * V) (M := 133 * u) hTt (F.ap_F1 R C) (F.ap_one le_rfl) hW hδ (by linarith)
    (by linarith) (by omega)
  rw [Matrix.mul_one] at hTF1
  have d3 := ap_mid (M := 188 * u) (Na := 0) hTF1 (F.ap_one (w := 0) le_rfl).le htq hW hδ (by omega)
  rw [Matrix.mul_one] at d3
  have d4 := ap_sand (E := 21 * V) (M := 244 * u) hTt (F.ap_F2 R C) F.ap_T hW hδ (by linarith) (by linarith) (by omega)
  have s1 := d1.add d2 (M := 189 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have s2 := s1.add d3 (M := 190 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have s3 := s2.add s2 (M := 191 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have s4 := s3.add d4 (M := 250 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  rw [← two_smul ℝ] at s4
  exact s4

end QD.Lib.Locality
