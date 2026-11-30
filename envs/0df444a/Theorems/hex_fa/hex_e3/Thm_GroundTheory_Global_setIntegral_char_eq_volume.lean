-- Prove2me | Theorems.hex_fa.hex_e3.Thm_GroundTheory_Global_setIntegral_char_eq_volume
-- name    : GroundTheory.Global.setIntegral_char_eq_volume
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:30.813576+00:00
-- url     : https://prove2.me/theorems/fae35e42-43d0-5222-8ca1-762ec53c469f
-- title:
--   Global: set Integral char eq volume
-- statement:
--   The Global construction uses the set Integral char eq volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L157-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L157-L162

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.setIntegral_char_eq_volume {χ : HeckeCharacter K}
    (hχ : ∀ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) = 1) :
    ∫ u in normOneFundamentalDomain K, (χ.toIdele (u : IdeleGroup K) : ℂ) ∂normOneMeasure K =
      ((normOneClassMeasure K Set.univ).toReal : ℂ) := by sorry
