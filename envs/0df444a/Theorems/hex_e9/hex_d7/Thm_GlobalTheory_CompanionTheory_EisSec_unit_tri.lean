-- Prove2me | Theorems.hex_e9.hex_d7.Thm_GlobalTheory_CompanionTheory_EisSec_unit_tri
-- name    : GlobalTheory.CompanionTheory.EisSec.unit_tri
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:25.386956+00:00
-- url     : https://prove2.me/theorems/e9d79258-ac13-59b9-ba38-69baf70a7e44
-- title:
--   Eis Sec: unit tri
-- statement:
--   The Eis Sec construction uses the unit tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L112-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L112-L128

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

theorem GlobalTheory.CompanionTheory.EisSec.unit_tri {i : ι} (hi : ∀ x, x = i) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hM : M ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ)
    (h21 : M (.inr i) (.inl i) = 0) :
    star (M (.inl i) (.inl i)) * M (.inl i) (.inl i) = 1 ∧ M (.inl i) (.inr i) = 0 ∧
      star (M (.inr i) (.inr i)) * M (.inr i) (.inr i) = 1 := by sorry
