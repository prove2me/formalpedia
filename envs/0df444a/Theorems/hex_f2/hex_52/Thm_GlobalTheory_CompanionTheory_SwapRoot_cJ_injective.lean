-- Prove2me | Theorems.hex_f2.hex_52.Thm_GlobalTheory_CompanionTheory_SwapRoot_cJ_injective
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cJ_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:22.156721+00:00
-- url     : https://prove2.me/theorems/f252198c-5f03-5b4a-a5cf-0f52bb2739e6
-- title:
--   Swap Root: c J injective
-- statement:
--   The Swap Root construction uses the c J injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L296-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L296-L299

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.cJ_injective (a : ℕ) (h : 2 * (a + 2) ≤ n) : Function.Injective (cJ n a h) := by sorry
