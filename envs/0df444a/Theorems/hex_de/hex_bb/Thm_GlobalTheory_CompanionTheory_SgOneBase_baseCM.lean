-- Prove2me | Theorems.hex_de.hex_bb.Thm_GlobalTheory_CompanionTheory_SgOneBase_baseCM
-- name    : GlobalTheory.CompanionTheory.SgOneBase.baseCM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:54:09.205641+00:00
-- url     : https://prove2.me/theorems/debb1eb4-934d-5c12-a9c3-88a20231255a
-- title:
--   Sg One Base: base CM
-- statement:
--   The Sg One Base construction uses the base CM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BaseCM.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BaseCM.lean#L11-L50

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_f8.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SgOneBase

theorem GlobalTheory.CompanionTheory.SgOneBase.baseCM : CMGood → BFix → BRat → BInt → BInf → BLg → BDel → BaseCM := by sorry
