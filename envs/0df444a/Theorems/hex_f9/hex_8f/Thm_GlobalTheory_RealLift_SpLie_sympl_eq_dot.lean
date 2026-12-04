-- Prove2me | Theorems.hex_f9.hex_8f.Thm_GlobalTheory_RealLift_SpLie_sympl_eq_dot
-- name    : GlobalTheory.RealLift.SpLie.sympl_eq_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:01:22.40314+00:00
-- url     : https://prove2.me/theorems/f98fb559-c70e-514f-8a3d-a068babef015
-- title:
--   Sp Lie: sympl eq dot
-- statement:
--   The Sp Lie construction uses the sympl eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L29-L34

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SpLie
open Matrix

theorem GlobalTheory.RealLift.SpLie.sympl_eq_dot {l : Type} [Fintype l] [DecidableEq l] (u v : l ⊕ l → ℝ) :
    sympl u v = -(u ⬝ᵥ (Matrix.J l ℝ *ᵥ v)) := by sorry
