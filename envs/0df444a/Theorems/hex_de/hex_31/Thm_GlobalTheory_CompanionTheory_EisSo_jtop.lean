-- Prove2me | Theorems.hex_de.hex_31.Thm_GlobalTheory_CompanionTheory_EisSo_jtop
-- name    : GlobalTheory.CompanionTheory.EisSo.jtop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:53:33.90038+00:00
-- url     : https://prove2.me/theorems/de313eb6-2667-54c5-80c5-8085d4d94988
-- title:
--   Eis So: jtop
-- statement:
--   The Eis So construction uses the jtop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Jtop.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Jtop.lean#L8-L53

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_b4.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Jtop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSo

theorem GlobalTheory.CompanionTheory.EisSo.jtop : JTop := by sorry
