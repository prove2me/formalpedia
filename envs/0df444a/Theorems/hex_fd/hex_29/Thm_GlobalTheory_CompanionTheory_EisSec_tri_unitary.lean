-- Prove2me | Theorems.hex_fd.hex_29.Thm_GlobalTheory_CompanionTheory_EisSec_tri_unitary
-- name    : GlobalTheory.CompanionTheory.EisSec.tri_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:10.681646+00:00
-- url     : https://prove2.me/theorems/fd298a0c-7a61-5f85-be0e-3c530429977c
-- title:
--   Eis Sec: tri unitary
-- statement:
--   The Eis Sec construction uses the tri unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L130-L133

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisSec.tri_unitary {i : ι} (hi : ∀ x, x = i) (c : ℂ) (hc : star c * c = 1) :
    (tri c 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by sorry
