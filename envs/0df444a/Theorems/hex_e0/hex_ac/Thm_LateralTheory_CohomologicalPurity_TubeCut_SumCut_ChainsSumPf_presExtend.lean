-- Prove2me | Theorems.hex_e0.hex_ac.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presExtend
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presExtend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:17.944308+00:00
-- url     : https://prove2.me/theorems/e0ac7e91-f875-5106-9884-51a6c98bb524
-- title:
--   Chains Sum Pf: pres Extend
-- statement:
--   The Chains Sum Pf construction uses the pres Extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L21-L33

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presExtend {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    (J : Type*) [Category* J] [HasColimitsOfShape J C] : PreservesColimitsOfShape J (e.extendFunctor C) := by sorry
