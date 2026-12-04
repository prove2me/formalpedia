-- Prove2me | Theorems.hex_e1.hex_ed.Thm_GroundTheory_Global_forall_normOne_eq_one_iff
-- name    : GroundTheory.Global.forall_normOne_eq_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:08:57.41582+00:00
-- url     : https://prove2.me/theorems/e1ede4cc-660d-5bf8-a7ea-5f9e6dc66fbb
-- title:
--   Global: forall norm One eq one iff
-- statement:
--   The Global construction uses the forall norm One eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L46-L66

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

theorem GroundTheory.Global.forall_normOne_eq_one_iff (χ : HeckeCharacter K) :
    (∀ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) = 1) ↔
      ∃ τ : ℝ, ∀ x : IdeleGroup K,
        (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by sorry
