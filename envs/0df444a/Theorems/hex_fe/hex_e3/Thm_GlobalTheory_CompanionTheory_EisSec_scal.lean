-- Prove2me | Theorems.hex_fe.hex_e3.Thm_GlobalTheory_CompanionTheory_EisSec_scal
-- name    : GlobalTheory.CompanionTheory.EisSec.scal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:25:12.854066+00:00
-- url     : https://prove2.me/theorems/fee377ee-b2d2-5a2d-8654-dbfc37c2abb1
-- title:
--   Eis Sec: scal
-- statement:
--   The Eis Sec construction uses the scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L85-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L85-L104

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisSec.scal {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x) {e t b t' q q' d d' : K} (he : e * e = 1) (h1 : t * q = 1)
    (h2 : t' * q' = 1) (h3 : t * σ t' = 1) (h4 : e * t' * σ b + b * σ t' = 0) (h5 : d * d' = 1)
    (h6 : σ d = -(e * d)) :
    σ (t * q') = t * q' ∧ σ (t' * q) = t' * q ∧ σ (b * q' * d') = b * q' * d' := by sorry
