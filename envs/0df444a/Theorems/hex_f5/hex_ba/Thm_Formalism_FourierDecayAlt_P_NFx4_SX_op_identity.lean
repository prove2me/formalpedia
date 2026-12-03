-- Prove2me | Theorems.hex_f5.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_op_identity
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.op_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:48:15.042489+00:00
-- url     : https://prove2.me/theorems/f5bacaa7-8671-5b26-a5c3-79fc6c3b18f1
-- title:
--   SX: op identity
-- statement:
--   The SX construction uses the op identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2521-L2530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2521-L2530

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
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)

theorem Formalism.FourierDecayAlt.P.NFx4.SX.op_identity (u v : ℂ) :
    (u - v) • (L.GG * L.m0 u * L.GG * L.l0 v - L.GG * L.l0 v * L.GG * L.m0 u) -
      L.GG * L.GG * (L.m0 v * L.l0 v - L.m0 u * L.l0 u) =
    (u - v) • (L.GG * L.GG * (L.nabs * L.nab - L.nab * L.nabs) +
      (1 + u + v) • (L.ζ * L.ζb - L.GG)) := by sorry
