-- Prove2me | Theorems.hex_ea.hex_2f.Thm_GlobalTheory_HoweR_TensQuad_atPl_one
-- name    : GlobalTheory.HoweR.TensQuad.atPl_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:18.174269+00:00
-- url     : https://prove2.me/theorems/ea2f192d-36e9-5774-9db3-2e88a4734eeb
-- title:
--   Tens Quad: at Pl one
-- statement:
--   The Tens Quad construction uses the at Pl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L29-L33

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_55.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensQuad
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem GlobalTheory.HoweR.TensQuad.atPl_one (w : T) : atPl w (1 : Module.End ℂ (V w)) = 1 := by sorry
