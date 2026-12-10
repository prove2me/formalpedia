-- Prove2me | Theorems.hex_fc.hex_10.Thm_GlobalTheory_TorRef_freeClosedSt
-- name    : GlobalTheory.TorRef.freeClosedSt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:40:32.552476+00:00
-- url     : https://prove2.me/theorems/fc10dd39-8312-50f7-b054-618dd9c279ac
-- title:
--   Tor Ref: free Closed St
-- statement:
--   The Tor Ref construction uses the free Closed St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeClosedHolds.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeClosedHolds.lean#L18-L25

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansionStatement
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamiliesStatement
import Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSectionsStatement
import Definitions.hex_c1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionConstantTermIndependentStatement
import Definitions.hex_a9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.freeClosedSt : FreeClosedSt := by sorry
