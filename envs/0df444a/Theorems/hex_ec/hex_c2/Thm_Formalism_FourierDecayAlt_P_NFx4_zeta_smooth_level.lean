-- Prove2me | Theorems.hex_ec.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx4_zeta_smooth_level
-- name    : Formalism.FourierDecayAlt.P.NFx4.zeta_smooth_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:39:33.53582+00:00
-- url     : https://prove2.me/theorems/ecc231a9-248f-4558-8eb5-d02b277c3eea
-- title:
--   NFx4: zeta smooth level
-- statement:
--   The NFx4 construction uses the zeta smooth level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L760-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L760-L792

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)

theorem Formalism.FourierDecayAlt.P.NFx4.zeta_smooth_level (hD : IsOpen D) (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (Y : ℂ) :
    tL k r z z' i Y 1 0 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 1 0 h g - dZ f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g ∧
    tL k r z z' i Y 1 1 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g ∧
    tL k r z z' i Y 0 1 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 0 1 h g + dZb f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g := by sorry
