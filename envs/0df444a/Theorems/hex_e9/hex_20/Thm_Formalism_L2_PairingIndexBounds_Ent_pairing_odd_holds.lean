-- Prove2me | Theorems.hex_e9.hex_20.Thm_Formalism_L2_PairingIndexBounds_Ent_pairing_odd_holds
-- name    : Formalism.L2.PairingIndexBounds.Ent.pairing_odd_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:39.513131+00:00
-- url     : https://prove2.me/theorems/e920fc2f-ef7f-5db6-9b13-f6c08519a4a3
-- title:
--   Ent: pairing odd holds
-- statement:
--   The Ent construction uses the pairing odd holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L487-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L487-L526

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.pairing_odd_holds : PairO := by sorry
