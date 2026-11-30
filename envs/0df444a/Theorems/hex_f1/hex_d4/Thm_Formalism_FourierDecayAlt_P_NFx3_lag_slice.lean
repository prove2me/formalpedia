-- Prove2me | Theorems.hex_f1.hex_d4.Thm_Formalism_FourierDecayAlt_P_NFx3_lag_slice
-- name    : Formalism.FourierDecayAlt.P.NFx3.lag_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:49:26.557657+00:00
-- url     : https://prove2.me/theorems/f1d4e602-3dbe-4740-8966-4c4fd946307c
-- title:
--   NFx3: lag slice
-- statement:
--   The NFx3 construction uses the lag slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L325-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L325-L338

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (Xo : ActualOps k r z z' π π')

theorem Formalism.FourierDecayAlt.P.NFx3.lag_slice (Y0 : ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    (hx : ∀ ρ σ, ρ ≠ σ → x ρ ≠ x σ) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (dec : ι → Mx k r → (Wq →L[ℂ] Wp))
    (hsm : ∀ σ, SmoothLev k r (Fin.last r) (Qx5.Dp k r z z') (dec σ))
    (hev : ∀ σ, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      tL k r z z' (Fin.last r) Y0 1 1 (dec σ) g = ((GGl k r z z' g : ℂ) * x σ) • dec σ g)
    (Ψ : RadSp k r z z' π π') (a : ι → ℂ)
    (hΨ : ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z', (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = ∑ σ, a σ • dec σ g)
    (ρ : ι) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z') :
    ((aeval (Xo.fn 5 * Xo.t Y0 1 1) (lag x ρ) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
      a ρ • dec ρ g := by sorry
