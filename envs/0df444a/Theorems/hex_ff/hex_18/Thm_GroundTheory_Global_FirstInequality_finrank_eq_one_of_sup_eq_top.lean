-- Prove2me | Theorems.hex_ff.hex_18.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_sup_eq_top
-- name    : GroundTheory.Global.FirstInequality.finrank_eq_one_of_sup_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:28.705838+00:00
-- url     : https://prove2.me/theorems/ff18490e-6c34-4c1b-a045-ace3622ea3d0
-- title:
--   First Inequality: finrank eq one of sup eq top
-- statement:
--   The First Inequality construction uses the finrank eq one of sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequalityStatement.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequalityStatement.lean#L63-L66

import Mathlib
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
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
open NumberField
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

theorem GroundTheory.Global.FirstInequality.finrank_eq_one_of_sup_eq_top (hFI : FirstInequality.{u})
    (h : (ideleNorm K L).range ⊔ (IdeleGroup.diagonal K).range = ⊤) :
    Module.finrank K L = 1 := by sorry
