-- Prove2me | Theorems.hex_e2.hex_f6.Thm_GlobalTheory_LocAcyc_keyLocal_of
-- name    : GlobalTheory.LocAcyc.keyLocal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:17:11.206836+00:00
-- url     : https://prove2.me/theorems/e2f68dd4-e6eb-5915-9789-c8b634641e36
-- title:
--   Loc Acyc: key Local of
-- statement:
--   The Loc Acyc construction uses the key Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivial.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivial.lean#L14-L18

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_e1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialGenericFibreOfStrictHenselClosedFibStatement
import Definitions.hex_11.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibreStatement
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyGenericOfKeyClosedPtsStatement
import Definitions.hex_49.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOriginStatement
import Definitions.hex_4e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.keyLocal_of (h1 : KeyClosedPts) (h2 : KeyGeneric) : KeyLocal := by sorry
