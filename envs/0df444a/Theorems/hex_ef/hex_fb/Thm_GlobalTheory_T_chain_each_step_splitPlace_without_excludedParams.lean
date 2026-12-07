-- Prove2me | Theorems.hex_ef.hex_fb.Thm_GlobalTheory_T_chain_each_step_splitPlace_without_excludedParams
-- name    : GlobalTheory.T.chain_each_step_splitPlace_without_excludedParams
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:35:09.873997+00:00
-- url     : https://prove2.me/theorems/effb05b2-a7db-5199-b3b1-ed09b3fb5dd3
-- title:
--   T: chain each step split Place without excluded Params
-- statement:
--   The T construction uses the chain each step split Place without excluded Params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainEachStepSplitPlaceWithoutExcludedParamsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainEachStepSplitPlaceWithoutExcludedParamsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParams
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParamsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainNS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chain_each_step_splitPlace_without_excludedParams : ∀ D : D7, ChainNS D := by sorry
