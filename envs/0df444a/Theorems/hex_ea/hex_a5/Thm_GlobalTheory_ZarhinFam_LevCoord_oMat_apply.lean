-- Prove2me | Theorems.hex_ea.hex_a5.Thm_GlobalTheory_ZarhinFam_LevCoord_oMat_apply
-- name    : GlobalTheory.ZarhinFam.LevCoord.oMat_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:31.999627+00:00
-- url     : https://prove2.me/theorems/eaa52035-402d-5db4-9aec-2c610d85cf7b
-- title:
--   Lev Coord: o Mat apply
-- statement:
--   The Lev Coord construction uses the o Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinProductLevelStructureEqMkPoint.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinProductLevelStructureEqMkPoint.lean#L41-L44

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_c1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductLevelStructureEqMkPoint
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.LevCoord

theorem GlobalTheory.ZarhinFam.LevCoord.oMat_apply (d : ℕ) (k : Fin 8) (p q : Fin 4 ⊕ Fin 4) :
    ((oMat d k : ord d) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) p q =
      if Sum.inl 0 = p ∧ sig k = q then 1 else 0 := by sorry
