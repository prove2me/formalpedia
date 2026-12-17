-- Prove2me | Theorems.hex_fc.hex_d1.Thm_GlobalTheory_HalfGeo_linSt
-- name    : GlobalTheory.HalfGeo.linSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:38.820268+00:00
-- url     : https://prove2.me/theorems/fcd1c906-1acf-5483-a1c4-25fd7c41b0ef
-- title:
--   Half Geo: lin St
-- statement:
--   The Half Geo construction uses the lin St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L26-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L26-L200

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_8d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HalfGeo

theorem GlobalTheory.HalfGeo.linSt : LinSt := by sorry
