-- Prove2me | Theorems.hex_f4.hex_92.Thm_GlobalTheory_T_nonempty_equiv_prodChosenIrrGL_pair_degreeZero
-- name    : GlobalTheory.T.nonempty_equiv_prodChosenIrrGL_pair_degreeZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:01.4721+00:00
-- url     : https://prove2.me/theorems/f492be76-9bb9-56f9-973b-06c1804176f1
-- title:
--   T: nonempty equiv prod Chosen Irr GL pair degree Zero
-- statement:
--   The T construction uses the nonempty equiv prod Chosen Irr GL pair degree Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivProdChosenIrrGLPairDegreeZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivProdChosenIrrGLPairDegreeZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_15.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_equiv_prodChosenIrrGL_pair_degreeZero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x z : IrrGL k) (hz : z.1 = 0) (hd : ∑ a, (![x, z] a).1 = x.1), Nonempty (x.rep.Equiv (prodIrr ![x, z] hd)) := by sorry
