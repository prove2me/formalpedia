-- Prove2me | Theorems.hex_fb.hex_70.Thm_Formalism_FourierDecayAlt_P_HilbertSchmidtNorm_localCores
-- name    : Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.localCores
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:49:23.506261+00:00
-- url     : https://prove2.me/theorems/fb70ad30-4fe8-565d-ad1a-98674d1aba3e
-- title:
--   Hilbert Schmidt Norm: local Cores
-- statement:
--   The Hilbert Schmidt Norm construction uses the local Cores property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDerivativeHolds.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDerivativeHolds.lean#L13-L45

import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
open Formalism.FourierDecayAlt.PB Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical

theorem Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.localCores : Formalism.FourierDecayAlt.PB.LocalCores := by sorry
