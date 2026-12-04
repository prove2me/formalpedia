-- Prove2me | Theorems.hex_ff.hex_e1.Thm_GlobalTheory_KFixIrr_TensProj_atPl_eq_zero_of_common
-- name    : GlobalTheory.KFixIrr.TensProj.atPl_eq_zero_of_common
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:29:56.526326+00:00
-- url     : https://prove2.me/theorems/ffe15c19-4e9f-50e4-8a28-a294f656ec01
-- title:
--   Tens Proj: at Pl eq zero of common
-- statement:
--   The Tens Proj construction uses the at Pl eq zero of common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L13-L23

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.KFixIrr.TensProj.atPl_eq_zero_of_common {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (w : ι) (F : Set (Module.End ℂ V)) (g : Module.End ℂ V) (hg : ∀ v, (∀ L ∈ F, L v = 0) → g v = 0)
    (T : ⨂[ℂ] _ : ι, V) (hT : ∀ L ∈ F, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w L T = 0) :
    GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w g T = 0 := by sorry
