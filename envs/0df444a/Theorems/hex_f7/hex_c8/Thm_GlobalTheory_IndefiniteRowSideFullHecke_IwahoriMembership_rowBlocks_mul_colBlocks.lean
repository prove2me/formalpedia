-- Prove2me | Theorems.hex_f7.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriMembership_rowBlocks_mul_colBlocks
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.rowBlocks_mul_colBlocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:30.757481+00:00
-- url     : https://prove2.me/theorems/f7c8add4-d21a-5157-b9c0-89770229ab4e
-- title:
--   Iwahori Membership: row Blocks mul col Blocks
-- statement:
--   The Iwahori Membership construction uses the row Blocks mul col Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L244-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L244-L254

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_84.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OppositeColumnLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.rowBlocks_mul_colBlocks (e : AE D) {a a' d₁ d₂ : ℕ} (hd : a + a' = d₁ + d₂) (h : GL (Fin (d₁ + d₂)) (AE D)) :
    yLeft e hd h * xTop e hd h + yRight e hd h * xBot e hd h = 0 := by sorry
