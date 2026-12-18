-- Prove2me | Theorems.hex_e7.hex_a1.Thm_GlobalTheory_ZarhinFam_RAct_E_sum
-- name    : GlobalTheory.ZarhinFam.RAct.E_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:40:28.868255+00:00
-- url     : https://prove2.me/theorems/e7a19228-8bc2-5d07-a5bc-49e0b2aa85b3
-- title:
--   RAct: E sum
-- statement:
--   The RAct construction uses the E sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L32-L37

import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderIsRingActionOnProduct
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
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.RAct
variable {M M' : Type*} [CommGroup M] [CommGroup M']

theorem GlobalTheory.ZarhinFam.RAct.E_sum {J : Type*} (s : Finset J) (x y : Fin 4 → M) (α β : J → Fin 4 → ℤ) :
    E x y (∑ j ∈ s, α j) (∑ j ∈ s, β j) = ∏ j ∈ s, E x y (α j) (β j) := by sorry
