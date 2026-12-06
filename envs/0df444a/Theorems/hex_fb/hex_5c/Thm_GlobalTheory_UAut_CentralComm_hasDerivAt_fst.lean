-- Prove2me | Theorems.hex_fb.hex_5c.Thm_GlobalTheory_UAut_CentralComm_hasDerivAt_fst
-- name    : GlobalTheory.UAut.CentralComm.hasDerivAt_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:35:15.566597+00:00
-- url     : https://prove2.me/theorems/fb5ca1b2-e86d-54df-9bf9-cf4f5a51ab4f
-- title:
--   Central Comm: has Deriv At fst
-- statement:
--   The Central Comm construction uses the has Deriv At fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L14-L16

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm

theorem GlobalTheory.UAut.CentralComm.hasDerivAt_fst {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : ℝ × X → ℂ}
    (hH : Differentiable ℝ H) (x : X) : HasDerivAt (fun t => H (t, x)) (fderiv ℝ H (0, x) (1, 0)) 0 := by sorry
