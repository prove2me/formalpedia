-- Prove2me | Theorems.hex_e9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBI_unipotent_level_zero_eq_one
-- name    : Formalism.FourierDecayAlt.P.PBI.unipotent_level_zero_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:13:01.051176+00:00
-- url     : https://prove2.me/theorems/e95ba2ea-7381-442f-b686-b73ba12684d1
-- title:
--   PBI: unipotent level zero eq one
-- statement:
--   The PBI construction uses the unipotent level zero eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentLevelZeroEqOne.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentLevelZeroEqOne.lean#L48-L53

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate Matrix
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBI.unipotent_level_zero_eq_one {k r' : ℕ} (hr : r' = 0) (m : B.Mat k r') (hm : m ∈ Nset k r') : m = 1 := by sorry
