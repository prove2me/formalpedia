-- Prove2me | Theorems.hex_e2.hex_6f.Thm_GroundTheory_Global_archExponent_spec
-- name    : GroundTheory.Global.archExponent_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:02:59.469984+00:00
-- url     : https://prove2.me/theorems/e26fa81a-31ef-5f1f-94a6-fa6f7d080785
-- title:
--   Global: arch Exponent spec
-- statement:
--   The Global construction uses the arch Exponent spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L23-L25

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.archExponent_spec (w : InfinitePlace K) (χ : HeckeCharacter K) (t : {x : ℝ // 0 < x}) :
    (χ.toIdele (moduleSection w t) : ℂ) = ((t : ℝ) : ℂ) ^ ((archExponent w χ : ℂ) * I) := by sorry
