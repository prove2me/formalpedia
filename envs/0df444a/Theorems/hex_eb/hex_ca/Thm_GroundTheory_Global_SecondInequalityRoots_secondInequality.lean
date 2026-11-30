-- Prove2me | Theorems.hex_eb.hex_ca.Thm_GroundTheory_Global_SecondInequalityRoots_secondInequality
-- name    : GroundTheory.Global.SecondInequalityRoots.secondInequality
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:53.785014+00:00
-- url     : https://prove2.me/theorems/ebcaf318-3dd7-51f1-b772-cd4ef1db0e2c
-- title:
--   Second Inequality Roots: second Inequality
-- statement:
--   The Second Inequality Roots construction uses the second Inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Reduction.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Reduction.lean#L69-L72

import Mathlib
import Definitions.hex_1d.hex_a8.Def_GroundTheory_GlobalFields_SecondInequality_PrimeDegree
import Definitions.hex_ff.hex_f9.Def_GroundTheory_GlobalFields_SecondInequality_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField Module IntermediateField
universe u

theorem GroundTheory.Global.SecondInequalityRoots.secondInequality (hR : SecondInequalityRoots.{u}) :
    SecondInequality.{u} := by sorry
