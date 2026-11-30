-- Prove2me | Theorems.hex_fb.hex_30.Thm_P2M_GlobalTheory_Shin_ListProd_deg_perm__aebf3c7e69a6
-- name    : P2M_GlobalTheory_Shin_ListProd_deg_perm__aebf3c7e69a6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:27.078862+00:00
-- url     : https://prove2.me/theorems/fb30f558-3598-46a5-9a96-ddfbb4dee502
-- title:
--   P2 M Global Theory Shin List Prod deg perm  aebf3c7e69a6: P2 M Global Theory Shin List Prod deg perm  aebf3c7e69a6
-- statement:
--   The P2 M Global Theory Shin List Prod deg perm  aebf3c7e69a6 construction uses the P2 M Global Theory Shin List Prod deg perm  aebf3c7e69a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListProperties.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListProperties.lean#L21-L22

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssocStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_fc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLCommStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ListProd
variable {F : Type} [Field F]

theorem P2M_GlobalTheory_Shin_ListProd_deg_perm__aebf3c7e69a6 {L L' : List (ℕ × ℕ)} (h : L.Perm L') : deg L = deg L' := by sorry

alias «GlobalTheory».«Shin».«ListProd».«deg_perm'» := P2M_GlobalTheory_Shin_ListProd_deg_perm__aebf3c7e69a6
