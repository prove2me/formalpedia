-- Prove2me | Theorems.hex_eb.hex_60.Thm_GlobalTheory_ZH_isMaximal_comap_maximalIdeal_OO
-- name    : GlobalTheory.ZH.isMaximal_comap_maximalIdeal_OO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:31:23.51802+00:00
-- url     : https://prove2.me/theorems/eb605d27-53a9-5c70-abea-3c8c3578f7f1
-- title:
--   ZH: is Maximal comap maximal Ideal OO
-- statement:
--   The ZH construction uses the is Maximal comap maximal Ideal OO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsMaximalComapMaximalIdealOO.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsMaximalComapMaximalIdealOO.lean#L54-L61

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ZH.isMaximal_comap_maximalIdeal_OO {A : Type*} [CommRing A] (φ : A →+* OO p) :
    ((maximalIdeal (OO p)).comap φ).IsMaximal := by sorry
