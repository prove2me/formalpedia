-- Prove2me | Theorems.hex_ee.hex_1b.Thm_GroundTheory_Global_CyclotomicSymbol_isClosed_setOf_restrictNormal_eq
-- name    : GroundTheory.Global.CyclotomicSymbol.isClosed_setOf_restrictNormal_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:12:27.575357+00:00
-- url     : https://prove2.me/theorems/ee1b2c74-2f1c-5855-8a97-ebf41618c249
-- title:
--   Cyclotomic Symbol: is Closed set Of restrict Normal eq
-- statement:
--   The Cyclotomic Symbol construction uses the is Closed set Of restrict Normal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L64-L83

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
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
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic

theorem GroundTheory.Global.CyclotomicSymbol.isClosed_setOf_restrictNormal_eq (F : FiniteSubfield) [IsGalois ℚ F.1]
    (t : F.1 ≃ₐ[ℚ] F.1) : IsClosed {g : ℚ̄ ≃ₐ[ℚ] ℚ̄ | g.restrictNormal F.1 = t} := by sorry
