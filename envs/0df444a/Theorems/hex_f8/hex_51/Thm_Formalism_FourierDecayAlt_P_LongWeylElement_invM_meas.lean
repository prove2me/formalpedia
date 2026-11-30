-- Prove2me | Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
-- name    : Formalism.FourierDecayAlt.P.LongWeylElement.invM_meas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T16:48:43.377166+00:00
-- url     : https://prove2.me/theorems/f851aec5-6a89-49f3-b75a-9a609fe87344
-- title:
--   Long Weyl Element: inv M meas
-- statement:
--   The Long Weyl Element construction uses the inv M meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L716-L721
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L716-L721

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
variable {k r r' : ℕ}

theorem Formalism.FourierDecayAlt.P.LongWeylElement.invM_meas : Measurable (invM : Mt k r → Mt k r) := by sorry
