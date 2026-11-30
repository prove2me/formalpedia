-- Prove2me | Theorems.hex_de.hex_5b.Thm_GlobalTheory_TorCls_AtP_inclG_one_bijective
-- name    : GlobalTheory.TorCls.AtP.inclG_one_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:35:07.686377+00:00
-- url     : https://prove2.me/theorems/de5b0bf6-d514-46e6-91ed-717071db743b
-- title:
--   At P: incl G one bijective
-- statement:
--   The At P construction uses the incl G one bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L62-L76

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.AtP.inclG_one_bijective (G : HTGroup p) : Function.Bijective (inclG G 1) := by sorry
