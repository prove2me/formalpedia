-- Prove2me | Theorems.hex_f5.hex_bf.Thm_GlobalTheory_ZarhinFam_zClsDiag_sum_sig
-- name    : GlobalTheory.ZarhinFam.zClsDiag_sum_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:23.043656+00:00
-- url     : https://prove2.me/theorems/f5bf01ff-57a8-5086-9339-4d43a8f41fe6
-- title:
--   Zarhin Fam: z Cls Diag sum sig
-- statement:
--   The Zarhin Fam construction uses the z Cls Diag sum sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NsmulZarhinDiagonalClassEqForm.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NsmulZarhinDiagonalClassEqForm.lean#L43-L47

import Mathlib
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_ac.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulZarhinDiagonalClassEqForm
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
open GlobalTheory GlobalTheory.ZarhinFam
open GlobalTheory.CechPic GlobalTheory.AbDual

theorem GlobalTheory.ZarhinFam.zClsDiag_sum_sig {M : Type*} [AddCommMonoid M] (F : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → M) :
    ∑ kl : Fin 8 × Fin 8, F (sig kl.1) (sig kl.2) = ∑ s, ∑ t, F s t := by sorry
