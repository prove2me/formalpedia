-- Prove2me | Theorems.hex_e7.hex_89.Thm_Formalism_FourierDecayAlt_P_PBN_MC_cI_inj
-- name    : Formalism.FourierDecayAlt.P.PBN.MC.cI_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:10:46.567902+00:00
-- url     : https://prove2.me/theorems/e78978e5-f5fd-52f9-9dac-c9222eff3209
-- title:
--   MC: c I inj
-- statement:
--   The MC construction uses the c I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RootVectorActionCutoff.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RootVectorActionCutoff.lean#L21-L22

import Definitions.hex_20.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainX1
import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.PBN.MC.cI_inj : Function.Injective (cI (k := k) (r := r)) := by sorry
