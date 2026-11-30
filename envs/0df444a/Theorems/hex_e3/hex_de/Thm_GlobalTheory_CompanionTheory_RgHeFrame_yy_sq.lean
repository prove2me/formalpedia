-- Prove2me | Theorems.hex_e3.hex_de.Thm_GlobalTheory_CompanionTheory_RgHeFrame_yy_sq
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.yy_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:09.196641+00:00
-- url     : https://prove2.me/theorems/e3dec92b-1282-50a2-b287-5067edb803a0
-- title:
--   Rg He Frame: yy sq
-- statement:
--   The Rg He Frame construction uses the yy sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryInterlacingRealization.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryInterlacingRealization.lean#L38-L44

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentityStatement
import Definitions.hex_5a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionOffDiagonalIdentityStatement
import Definitions.hex_13.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentityStatement
import Definitions.hex_f7.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryInterlacingRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgHeFrame.yy_sq {ε' : Fin n → Bool} {d : Fin (n + 1) → ℝ} {d' : Fin n → ℝ} {j : Fin n}
    (h : 0 < -(sg (ε' j) * pfR d d' j)) :
    sg (ε' j) * (yy ε' d d' j * yy ε' d d' j) = -pfR d d' j := by sorry
