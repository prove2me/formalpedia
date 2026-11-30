-- Prove2me | Theorems.hex_ef.hex_28.Thm_GlobalTheory_K4_isPrimitiveRoot_topZeta
-- name    : GlobalTheory.K4.isPrimitiveRoot_topZeta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:20.538327+00:00
-- url     : https://prove2.me/theorems/ef2814c6-fee6-53d8-9834-c79d01a96921
-- title:
--   K4: is Primitive Root top Zeta
-- statement:
--   The K4 construction uses the is Primitive Root top Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsPrimitiveRootTopZeta.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsPrimitiveRootTopZeta.lean#L122-L126

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl

theorem GlobalTheory.K4.isPrimitiveRoot_topZeta [IsAlgClosed Ω] (X : Tower Ω ε) (M : ℕ) {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    IsPrimitiveRoot (topZeta X M l n) (l ^ n) := by sorry
