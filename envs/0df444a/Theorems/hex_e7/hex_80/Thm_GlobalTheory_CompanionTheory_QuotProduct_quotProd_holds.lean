-- Prove2me | Theorems.hex_e7.hex_80.Thm_GlobalTheory_CompanionTheory_QuotProduct_quotProd_holds
-- name    : GlobalTheory.CompanionTheory.QuotProduct.quotProd_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:08:41.811212+00:00
-- url     : https://prove2.me/theorems/e7805528-181e-5433-98a5-0b639866cfcb
-- title:
--   Quot Product: quot Prod holds
-- statement:
--   The Quot Product construction uses the quot Prod holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralProdSubgroup.lean#L76-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralProdSubgroup.lean#L76-L101

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_d0.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralProdSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotProduct

theorem GlobalTheory.CompanionTheory.QuotProduct.quotProd_holds : PositivityTheory.Rg.BcB.D4.QuotProd := by sorry
