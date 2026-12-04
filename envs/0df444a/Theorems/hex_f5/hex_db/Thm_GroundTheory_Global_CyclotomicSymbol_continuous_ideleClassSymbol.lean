-- Prove2me | Theorems.hex_f5.hex_db.Thm_GroundTheory_Global_CyclotomicSymbol_continuous_ideleClassSymbol
-- name    : GroundTheory.Global.CyclotomicSymbol.continuous_ideleClassSymbol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:24.219263+00:00
-- url     : https://prove2.me/theorems/f5dbdd91-3bcb-5161-b9c9-55be2d6c0937
-- title:
--   Cyclotomic Symbol: continuous idele Class Symbol
-- statement:
--   The Cyclotomic Symbol construction uses the continuous idele Class Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L83-L85

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
variable {L}

theorem GroundTheory.Global.CyclotomicSymbol.continuous_ideleClassSymbol (h : (diagonal K).range ≤ (ideleSymbol K L).ker) :
    Continuous (ideleClassSymbol L h) := by sorry
