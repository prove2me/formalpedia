-- Prove2me | Theorems.hex_f3.hex_fb.Thm_PositivityTheory_Xgp_c_bm_exists_hom_gram_pos
-- name    : PositivityTheory.Xgp.c_bm_exists_hom.gram_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:47.165391+00:00
-- url     : https://prove2.me/theorems/f3fbd0cf-748b-5e57-b2b4-ebefa9287ee1
-- title:
--   c bm exists hom: gram pos
-- statement:
--   The c bm exists hom construction uses the gram pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorIJConjTranspose.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorIJConjTranspose.lean#L86-L90

import Mathlib
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {N j : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_hom.gram_pos {G h : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosDef) (hh : h.det ≠ 0) (C : Finset (Fin N)) :
    0 < (minorIJ (hᴴ * G * h) C C).re := by sorry
