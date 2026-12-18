-- Prove2me | Theorems.hex_e2.hex_64.Thm_GlobalTheory_ZarhinFam_AdjPf_add_prod
-- name    : GlobalTheory.ZarhinFam.AdjPf.add_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:13:15.773791+00:00
-- url     : https://prove2.me/theorems/e264710e-2129-523f-bd72-37210cc603ab
-- title:
--   Adj Pf: add prod
-- statement:
--   The Adj Pf construction uses the add prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L17-L22

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {U V C : Type*} [CommGroup U] [CommGroup V] [AddCommGroup C]

theorem GlobalTheory.ZarhinFam.AdjPf.add_prod {f : U → C} (hf : ∀ a a', f (a * a') = f a + f a') (g k : Fin 4 → U) (n m : Fin 4 → ℤ) :
    f (∏ j, (g j ^ n j * k j ^ m j)) = ∑ j, (n j • f (g j) + m j • f (k j)) := by sorry
