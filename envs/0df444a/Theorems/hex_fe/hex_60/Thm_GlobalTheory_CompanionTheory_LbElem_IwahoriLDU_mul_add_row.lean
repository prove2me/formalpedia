-- Prove2me | Theorems.hex_fe.hex_60.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mul_add_row
-- name    : GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.mul_add_row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:38:08.595663+00:00
-- url     : https://prove2.me/theorems/fe609bd9-e339-5954-8909-e9247b9b2e59
-- title:
--   Iwahori LDU: mul add row
-- statement:
--   The Iwahori LDU construction uses the mul add row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L99-L102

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

theorem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.mul_add_row {N : ℕ} (p : Fin N) (w : Fin N → k) (A : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    (A * (1 + Matrix.of fun i j => if i = p then w j else 0)) i j = A i j + A i p * w j := by sorry
