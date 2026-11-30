-- Prove2me | Theorems.hex_fa.hex_43.Thm_GlobalTheory_CompanionTheory_RgEisMG_leftGood_map
-- name    : GlobalTheory.CompanionTheory.RgEisMG.leftGood_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:32.300978+00:00
-- url     : https://prove2.me/theorems/fa4356f0-ba73-58dd-9db6-f4ae9de95030
-- title:
--   Rg Eis MG: left Good map
-- statement:
--   The Rg Eis MG construction uses the left Good map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MasterIdentity.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MasterIdentity.lean#L15-L20

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_21.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MasterIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisMG
open MeasureTheory Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem GlobalTheory.CompanionTheory.RgEisMG.leftGood_map {f : ℂ → X} {a : ℝ} (T : X →L[ℂ] Y) (h : LeftGood f a) :
    LeftGood (fun z => T (f z)) a := by sorry
