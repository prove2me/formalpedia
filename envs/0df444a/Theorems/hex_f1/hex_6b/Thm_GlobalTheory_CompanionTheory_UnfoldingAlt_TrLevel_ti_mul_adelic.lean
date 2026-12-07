-- Prove2me | Theorems.hex_f1.hex_6b.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_ti_mul_adelic
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_mul_adelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:29.1138+00:00
-- url     : https://prove2.me/theorems/f16b070c-9d14-5548-a529-a4e6a089615e
-- title:
--   Tr Level: ti mul adelic
-- statement:
--   The Tr Level construction uses the ti mul adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenSubgroupTransposeInvCompat.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenSubgroupTransposeInvCompat.lean#L33-L36

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_mul_adelic (a b : G3) : ti (a * b) = ti a * ti b := by sorry
