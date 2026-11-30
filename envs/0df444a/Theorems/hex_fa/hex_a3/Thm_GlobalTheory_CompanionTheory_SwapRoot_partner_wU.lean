-- Prove2me | Theorems.hex_fa.hex_a3.Thm_GlobalTheory_CompanionTheory_SwapRoot_partner_wU
-- name    : GlobalTheory.CompanionTheory.SwapRoot.partner_wU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:24:39.292377+00:00
-- url     : https://prove2.me/theorems/faa38a6b-b5e1-5a0c-868f-830252f81b17
-- title:
--   Swap Root: partner w U
-- statement:
--   The Swap Root construction uses the partner w U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L13-L20

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_b5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.SwapRoot.partner_wU (σ : L →+* L) : partner σ (wU L) = w2 L := by sorry
