-- Prove2me | Theorems.hex_f4.hex_c2.Thm_GlobalTheory_RayEv_CocRatio_gam_injective
-- name    : GlobalTheory.RayEv.CocRatio.gam_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:43:13.955559+00:00
-- url     : https://prove2.me/theorems/f4c21027-68ff-5024-bf6a-aa3fbecb8f2e
-- title:
--   Coc Ratio: gam injective
-- statement:
--   The Coc Ratio construction uses the gam injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFrameThetaRelation.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFrameThetaRelation.lean#L23-L25

import Mathlib
import Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrRatio
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RayEv
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.CocRatio
open Formalism.MainNotions.ModuliIntegralCharts.H1

theorem GlobalTheory.RayEv.CocRatio.gam_injective (B : Type) [CommRing B] : Function.Injective (GaugeR.gam B) := by sorry
