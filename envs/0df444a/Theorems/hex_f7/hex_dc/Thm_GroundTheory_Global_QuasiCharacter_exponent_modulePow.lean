-- Prove2me | Theorems.hex_f7.hex_dc.Thm_GroundTheory_Global_QuasiCharacter_exponent_modulePow
-- name    : GroundTheory.Global.QuasiCharacter.exponent_modulePow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:49:03.711819+00:00
-- url     : https://prove2.me/theorems/f7dc21a5-6781-5f09-a94e-098ace577721
-- title:
--   Quasi Character: exponent module Pow
-- statement:
--   The Quasi Character construction uses the exponent module Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L123-L125

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
variable (ψ : QuasiCharacter K)

theorem GroundTheory.Global.QuasiCharacter.exponent_modulePow (σ : ℝ) : (modulePow (σ : ℂ) : QuasiCharacter K).exponent = σ := by sorry
