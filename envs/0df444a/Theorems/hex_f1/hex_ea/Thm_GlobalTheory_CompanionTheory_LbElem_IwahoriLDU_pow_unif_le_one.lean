-- Prove2me | Theorems.hex_f1.hex_ea.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_pow_unif_le_one
-- name    : GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.pow_unif_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:55.506151+00:00
-- url     : https://prove2.me/theorems/f1eaa66e-b6fd-539a-8753-79aeb0893335
-- title:
--   Iwahori LDU: pow unif le one
-- statement:
--   The Iwahori LDU construction uses the pow unif le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L49-L50

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.pow_unif_le_one (m : ℕ) : uniformizer k ^ m ≤ 1 := by sorry
