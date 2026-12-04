-- Prove2me | Theorems.hex_ef.hex_22.Thm_GlobalTheory_T_generators_in_dual_weyl_module
-- name    : GlobalTheory.T.generators_in_dual_weyl_module
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:29:39.347167+00:00
-- url     : https://prove2.me/theorems/ef229e4c-49cf-590c-9a5e-8f246ad36843
-- title:
--   T: generators in dual weyl module
-- statement:
--   The T construction uses the generators in dual weyl module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorsInDualWeylModuleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorsInDualWeylModuleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_31.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModule
import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generators_in_dual_weyl_module : ∀ (K : Type) [Field K] (n : ℕ) (lam : DomWeight (n + 1)) (sg : DomWeight n), GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.Interlace lam sg → GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.EqualLast lam sg → ∀ t : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.Gen lam sg, GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.piGen K lam sg t ∈ dualWeyl K n n sg.natW ∧ ∃ G : BP K n, bmLift K n (lamN lam) (fun s => lamN lam s - sg.natW s) (GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.piGen K lam sg t) G ∧ GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.phiGen K lam sg t = incl K n G := by sorry
