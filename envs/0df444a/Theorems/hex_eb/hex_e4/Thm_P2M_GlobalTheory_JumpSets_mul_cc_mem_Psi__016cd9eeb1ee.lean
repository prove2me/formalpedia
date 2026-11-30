-- Prove2me | Theorems.hex_eb.hex_e4.Thm_P2M_GlobalTheory_JumpSets_mul_cc_mem_Psi__016cd9eeb1ee
-- name    : P2M_GlobalTheory_JumpSets_mul_cc_mem_Psi__016cd9eeb1ee
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:31.224336+00:00
-- url     : https://prove2.me/theorems/ebe4ff53-e8d8-522a-9d02-cfa6dfc7abe3
-- title:
--   P2 M Global Theory Jump Sets mul cc mem Psi  016cd9eeb1ee: P2 M Global Theory Jump Sets mul cc mem Psi  016cd9eeb1ee
-- statement:
--   The P2 M Global Theory Jump Sets mul cc mem Psi  016cd9eeb1ee construction uses the P2 M Global Theory Jump Sets mul cc mem Psi  016cd9eeb1ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1050-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1050-L1056

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Classical
variable {D : D7}

theorem P2M_GlobalTheory_JumpSets_mul_cc_mem_Psi__016cd9eeb1ee {φ : Formalism.HC.Frame} {g : φ.GG} (hg : g ∉ φ.Psi) :
    g * φ.cc ∈ φ.Psi := by sorry

alias «GlobalTheory».«JumpSets».«mul_cc_mem_Psi'» := P2M_GlobalTheory_JumpSets_mul_cc_mem_Psi__016cd9eeb1ee
