-- Prove2me | Theorems.hex_ea.hex_c1.Thm_GlobalTheory_CompanionTheory_RgEisGal_isOpen_convex_Om2
-- name    : GlobalTheory.CompanionTheory.RgEisGal.isOpen_convex_Om2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:58:24.131715+00:00
-- url     : https://prove2.me/theorems/eac17c08-b1bf-47cf-ae43-ecd750bf7669
-- title:
--   Rg Eis Gal: is Open convex Om2
-- statement:
--   The Rg Eis Gal construction uses the is Open convex Om2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChamberPairThreeFour.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChamberPairThreeFour.lean#L95-L98

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_6b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAffLine
import Definitions.hex_eb.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChamberPairThreeFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisGal

theorem GlobalTheory.CompanionTheory.RgEisGal.isOpen_convex_Om2 (N r : ℝ) : IsOpen (Om2 N r) ∧ Convex ℝ (Om2 N r) := by sorry
