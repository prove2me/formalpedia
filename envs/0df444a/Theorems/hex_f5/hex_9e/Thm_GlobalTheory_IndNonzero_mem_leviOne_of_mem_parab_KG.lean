-- Prove2me | Theorems.hex_f5.hex_9e.Thm_GlobalTheory_IndNonzero_mem_leviOne_of_mem_parab_KG
-- name    : GlobalTheory.IndNonzero.mem_leviOne_of_mem_parab_KG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:40.345066+00:00
-- url     : https://prove2.me/theorems/f59ea296-e301-5129-b69a-a3df84748aa6
-- title:
--   Ind Nonzero: mem levi One of mem parab KG
-- statement:
--   The Ind Nonzero construction uses the mem levi One of mem parab KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedModuleNontrivial.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedModuleNontrivial.lean#L13-L31

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_64.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLeviStatement
import Definitions.hex_af.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousSectionLeviEquivariantStatement
import Definitions.hex_b9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOfIwasawaContinuousStatement
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedFunctionL2PositiveStatement
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndNonzero

theorem GlobalTheory.IndNonzero.mem_leviOne_of_mem_parab_KG {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
    (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) {p : UJ ε} (hp : p ∈ parab ε W) (hk : p ∈ KG ε) :
    p ∈ leviOne ε W := by sorry
