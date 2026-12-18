-- Prove2me | Theorems.hex_e3.hex_55.Thm_P2M_GlobalTheory_ZarhinFam_SpanFam_sum_single_diag__3875cc57331c
-- name    : P2M_GlobalTheory_ZarhinFam_SpanFam_sum_single_diag__3875cc57331c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:10:45.357927+00:00
-- url     : https://prove2.me/theorems/e3558c5f-9f2a-54a1-b9cd-1ef009378b39
-- title:
--   P2 M Global Theory Zarhin Fam Span Fam sum single diag  3875cc57331c: P2 M Global Theory Zarhin Fam Span Fam sum single diag  3875cc57331c
-- statement:
--   The P2 M Global Theory Zarhin Fam Span Fam sum single diag  3875cc57331c construction uses the P2 M Global Theory Zarhin Fam Span Fam sum single diag  3875cc57331c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L68-L74

import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_d9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinOrderSpanningFamilyPosDefMatrix
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.SpanFam

theorem P2M_GlobalTheory_ZarhinFam_SpanFam_sum_single_diag__3875cc57331c (c : ℤ) : ∑ k : Fin 4 ⊕ Fin 4, single k k c = c • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) := by sorry

alias «GlobalTheory».«ZarhinFam».«SpanFam».«sum_single_diag'» := P2M_GlobalTheory_ZarhinFam_SpanFam_sum_single_diag__3875cc57331c
