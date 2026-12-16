-- Prove2me | Theorems.hex_f6.hex_77.Thm_GlobalTheory_T_kernelClassSums_carry_chainComplexForms
-- name    : GlobalTheory.T.kernelClassSums_carry_chainComplexForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:26:15.759007+00:00
-- url     : https://prove2.me/theorems/f677a941-a200-53a8-a156-86ba849b076f
-- title:
--   T: kernel Class Sums carry chain Complex Forms
-- statement:
--   The T construction uses the kernel Class Sums carry chain Complex Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelClassSumsCarryChainComplexFormsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelClassSumsCarryChainComplexFormsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexForms
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_83.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.KerJ Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelClassSums_carry_chainComplexForms : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ColSide t → FormsPin t → OrbitPlaces.KFi D ex.tw := by sorry
