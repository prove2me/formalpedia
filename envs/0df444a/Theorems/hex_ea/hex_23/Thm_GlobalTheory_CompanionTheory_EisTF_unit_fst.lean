-- Prove2me | Theorems.hex_ea.hex_23.Thm_GlobalTheory_CompanionTheory_EisTF_unit_fst
-- name    : GlobalTheory.CompanionTheory.EisTF.unit_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:05:35.606981+00:00
-- url     : https://prove2.me/theorems/ea23732d-4484-4540-9ced-dc4c035a93bc
-- title:
--   Eis TF: unit fst
-- statement:
--   The Eis TF construction uses the unit fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L94-L98

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}

theorem GlobalTheory.CompanionTheory.EisTF.unit_fst [Fintype ι'] {v : ι' → InfiniteAdeleRing k} (hv : UnitVec v)
    (w : {w : InfinitePlace k // w.IsReal}) :
    ∑ j, ((homeomorphMixedSpace k (v j)).1 w) ^ 2 = 1 := by sorry
