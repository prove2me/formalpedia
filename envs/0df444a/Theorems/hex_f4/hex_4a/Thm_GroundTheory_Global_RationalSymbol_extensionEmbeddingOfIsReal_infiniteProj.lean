-- Prove2me | Theorems.hex_f4.hex_4a.Thm_GroundTheory_Global_RationalSymbol_extensionEmbeddingOfIsReal_infiniteProj
-- name    : GroundTheory.Global.RationalSymbol.extensionEmbeddingOfIsReal_infiniteProj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:44.735141+00:00
-- url     : https://prove2.me/theorems/f44a148f-0b61-5d2a-b079-e0542d25f624
-- title:
--   Rational Symbol: extension Embedding Of Is Real infinite Proj
-- statement:
--   The Rational Symbol construction uses the extension Embedding Of Is Real infinite Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L45-L50

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
variable (L) [IsMulCommutative (L ≃ₐ[ℚ] L)]

theorem GroundTheory.Global.RationalSymbol.extensionEmbeddingOfIsReal_infiniteProj (w : InfinitePlace ℚ) (y : IdeleGroup ℚ) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal (RationalIdeles.isReal_infinitePlace w)
      (infiniteProj w y : w.Completion) = (RationalIdeles.realPart y : ℝ) := by sorry
