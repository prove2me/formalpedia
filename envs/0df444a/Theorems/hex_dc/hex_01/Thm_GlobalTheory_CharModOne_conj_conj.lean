-- Prove2me | Theorems.hex_dc.hex_01.Thm_GlobalTheory_CharModOne_conj_conj
-- name    : GlobalTheory.CharModOne.conj_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:15:48.85656+00:00
-- url     : https://prove2.me/theorems/dc0172ed-8f5e-5143-adeb-61622e94d8a1
-- title:
--   Char Mod One: conj conj
-- statement:
--   The Char Mod One construction uses the conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterModulusOneAllEmbeddings.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterModulusOneAllEmbeddings.lean#L122-L124

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddings
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.CharModOne
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CharModOne.conj_conj (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry
