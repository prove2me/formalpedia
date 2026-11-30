-- Prove2me | Theorems.hex_dc.hex_0d.Thm_GlobalTheory_Compare_TeichmullerRoots_atPlace_eq
-- name    : GlobalTheory.Compare.TeichmullerRoots.atPlace_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:03:19.805266+00:00
-- url     : https://prove2.me/theorems/dc0d8b13-9c05-4cd9-a7dd-9e9d0a29c16d
-- title:
--   Teichmuller Roots: at Place eq
-- statement:
--   The Teichmuller Roots construction uses the at Place eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L188-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L188-L195

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Compare GlobalTheory.Compare.TeichmullerRoots
open Formalism.BasicNotions Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport
variable (D : D7)

theorem GlobalTheory.Compare.TeichmullerRoots.atPlace_eq (k : Fin 2) (v : D.nd.PlG k) (f : (ZMod (D.host.g k))[X]) :
    Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f) = (serAt D k v f).1 := by sorry
