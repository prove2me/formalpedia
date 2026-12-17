-- Prove2me | Theorems.hex_f3.hex_da.Thm_UpperTheory_Gal_Spc_facEx
-- name    : UpperTheory.Gal.Spc.facEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:12.856493+00:00
-- url     : https://prove2.me/theorems/f3da4262-d022-5c22-9883-74df4a808b5e
-- title:
--   Spc: fac Ex
-- statement:
--   The Spc construction uses the fac Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/FacEx.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/FacEx.lean#L7-L14

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_02.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PLocComm
import Definitions.hex_f8.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_FacEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem UpperTheory.Gal.Spc.facEx :
    UpperTheory.Gal.Spc.FacEx := by sorry
