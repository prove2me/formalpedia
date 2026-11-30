-- Prove2me | Theorems.hex_ee.hex_6e.Thm_GlobalTheory_CompanionTheory_ChiGamGlobal_chiGam_of
-- name    : GlobalTheory.CompanionTheory.ChiGamGlobal.chiGam_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:19:17.001959+00:00
-- url     : https://prove2.me/theorems/ee6e1d19-e171-5180-adbd-45cc6888b097
-- title:
--   Chi Gam Global: chi Gam of
-- statement:
--   The Chi Gam Global construction uses the chi Gam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L26-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L26-L62

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjCentMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChiGamGlobal

theorem GlobalTheory.CompanionTheory.ChiGamGlobal.chiGam_of (hI : OnlyIsotropic) (hP : PosY) (hC : ChainSum) : ChiGam := by sorry
