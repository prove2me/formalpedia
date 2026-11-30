-- Prove2me | Theorems.hex_f0.hex_16.Thm_GlobalTheory_RepOver_el_inj
-- name    : GlobalTheory.RepOver.el_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:53:04.576283+00:00
-- url     : https://prove2.me/theorems/f016a273-247b-516b-b17b-70e7e27bd565
-- title:
--   Rep Over: el inj
-- statement:
--   The Rep Over construction uses the el inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L60-L61

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.RepOver
variable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 1)

theorem GlobalTheory.RepOver.el_inj {V : Over S} {v v' : F.obj (op V)} (h : el F v = el F v') : v = v' := by sorry
