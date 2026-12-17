-- Prove2me | Theorems.hex_ef.hex_ae.Thm_GlobalTheory_ZarhinFam_AdjPf_blocks_bar
-- name    : GlobalTheory.ZarhinFam.AdjPf.blocks_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:01.226896+00:00
-- url     : https://prove2.me/theorems/efaed2ce-bfde-55ed-a408-bb624f42cff0
-- title:
--   Adj Pf: blocks bar
-- statement:
--   The Adj Pf construction uses the blocks bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L96-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L96-L109

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.AdjPf
open Matrix

theorem GlobalTheory.ZarhinFam.AdjPf.blocks_bar {d : ℕ} (hd : 0 < d) (N : ord d) :
    bA (bar d N : Matrix _ _ ℤ) + bC (bar d N : Matrix _ _ ℤ) * quat d = (bA N + bC N * quat d)ᵀ ∧
    bA (bar d N : Matrix _ _ ℤ) * (quat d)ᵀ + (d : ℤ) • bC (bar d N : Matrix _ _ ℤ) =
      ((d : ℤ) • bB d N + bE N * quat d)ᵀ ∧
    (d : ℤ) • bB d (bar d N : Matrix _ _ ℤ) + bE (bar d N : Matrix _ _ ℤ) * quat d =
      (bA N * (quat d)ᵀ + (d : ℤ) • bC N)ᵀ ∧
    bB d (bar d N : Matrix _ _ ℤ) * (quat d)ᵀ + bE (bar d N : Matrix _ _ ℤ) = (bB d N * (quat d)ᵀ + bE N)ᵀ := by sorry
