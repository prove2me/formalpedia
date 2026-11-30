-- Prove2me | Theorems.hex_e9.hex_65.Thm_GlobalTheory_CompanionTheory_QuotVan_haarQK
-- name    : GlobalTheory.CompanionTheory.QuotVan.haarQK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:09:01.792748+00:00
-- url     : https://prove2.me/theorems/e965babb-ac1d-52ef-9399-64243f1593a9
-- title:
--   Quot Van: haar QK
-- statement:
--   The Quot Van construction uses the haar QK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarQK.lean#L48-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarQK.lean#L48-L223

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_2a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan

theorem GlobalTheory.CompanionTheory.QuotVan.haarQK : HaarQK := by sorry
