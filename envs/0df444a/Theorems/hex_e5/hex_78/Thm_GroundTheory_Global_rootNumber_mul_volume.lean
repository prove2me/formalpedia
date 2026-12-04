-- Prove2me | Theorems.hex_e5.hex_78.Thm_GroundTheory_Global_rootNumber_mul_volume
-- name    : GroundTheory.Global.rootNumber_mul_volume
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:29:55.578154+00:00
-- url     : https://prove2.me/theorems/e578aa10-c480-51ce-86db-f67d53a8ca8e
-- title:
--   Global: root Number mul volume
-- statement:
--   The Global construction uses the root Number mul volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L125-L140

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)

theorem GroundTheory.Global.rootNumber_mul_volume :
    (1 : HeckeCharacter K).rootNumber *
      ((|(discr K : ℝ)| ^ (-(1 / 2 : ℝ)) * (normOneClassMeasure K univ).toReal : ℝ) : ℂ) =
      (dedekindZeta_residue K : ℂ) := by sorry
