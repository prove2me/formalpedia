-- Prove2me | Theorems.hex_de.hex_59.Thm_PositivityTheory_Groth_GrothendieckAssociativity_class_of_chosen_rep
-- name    : PositivityTheory.Groth.GrothendieckAssociativity.class_of_chosen_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:00:36.660801+00:00
-- url     : https://prove2.me/theorems/de59c727-0262-5fb7-9dc0-dd315d4b7b0f
-- title:
--   Grothendieck Associativity: class of chosen rep
-- statement:
--   The Grothendieck Associativity construction uses the class of chosen rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MulClassBasisRight.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MulClassBasisRight.lean#L33-L35

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeftStatement
import Definitions.hex_42.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MulClassBasisRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.GrothendieckAssociativity

theorem PositivityTheory.Groth.GrothendieckAssociativity.class_of_chosen_rep (x : IrrGL k) : cl0 (IrrGL.rep x) = sg x := by sorry
