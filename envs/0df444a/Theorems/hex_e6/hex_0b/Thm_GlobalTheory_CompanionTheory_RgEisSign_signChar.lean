-- Prove2me | Theorems.hex_e6.hex_0b.Thm_GlobalTheory_CompanionTheory_RgEisSign_signChar
-- name    : GlobalTheory.CompanionTheory.RgEisSign.signChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:29.231348+00:00
-- url     : https://prove2.me/theorems/e60b72f4-24e7-5fe6-9f0e-61c58c3e7071
-- title:
--   Rg Eis Sign: sign Char
-- statement:
--   The Rg Eis Sign construction uses the sign Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealComponentCoe.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealComponentCoe.lean#L58-L69

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_05.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealComponentCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSign
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEisSign.signChar : PositivityTheory.RgEis.TF.SignChar := by sorry
