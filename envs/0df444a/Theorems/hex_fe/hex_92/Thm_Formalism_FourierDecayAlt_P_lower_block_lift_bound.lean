-- Prove2me | Theorems.hex_fe.hex_92.Thm_Formalism_FourierDecayAlt_P_lower_block_lift_bound
-- name    : Formalism.FourierDecayAlt.P.lower_block_lift_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:34:18.748036+00:00
-- url     : https://prove2.me/theorems/fe920d77-1815-445b-9c3a-f9d4d7510a61
-- title:
--   P: lower block lift bound
-- statement:
--   The P construction uses the lower block lift bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolynomialTheoremsAssembly.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolynomialTheoremsAssembly.lean#L175-L177

import Definitions.hex_03.hex_ff.Def_Formalism_HermitianCurvature_LowerBlockNormalisedBoundFromComponents
import Definitions.hex_62.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondPolynomialClauses
import Definitions.hex_60.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremsAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.lower_block_lift_bound : Formalism.FourierDecayAlt.PairingProductCorollary.LowerBlockLiftBound := by sorry
