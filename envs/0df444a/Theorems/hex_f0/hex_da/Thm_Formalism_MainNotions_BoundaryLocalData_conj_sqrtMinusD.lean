-- Prove2me | Theorems.hex_f0.hex_da.Thm_Formalism_MainNotions_BoundaryLocalData_conj_sqrtMinusD
-- name    : Formalism.MainNotions.BoundaryLocalData.conj_sqrtMinusD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:09:40.777081+00:00
-- url     : https://prove2.me/theorems/f0da214d-0268-5584-aa6b-8c65aac40d8b
-- title:
--   Boundary Local Data: conj sqrt Minus D
-- statement:
--   The Boundary Local Data construction uses the conj sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L38-L43

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition

theorem Formalism.MainNotions.BoundaryLocalData.conj_sqrtMinusD (D : Formalism.BasicNotions.D7) :
    D.host.conj D.host.sqrtMinusD = -D.host.sqrtMinusD := by sorry
