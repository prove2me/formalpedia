-- Prove2me | Theorems.hex_fb.hex_17.Thm_GlobalTheory_Desc_GaussPt_gaussAt_vert
-- name    : GlobalTheory.Desc.GaussPt.gaussAt_vert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:01.434746+00:00
-- url     : https://prove2.me/theorems/fb17fb71-16dc-59ba-853f-433a7b97794a
-- title:
--   Gauss Pt: gauss At vert
-- statement:
--   The Gauss Pt construction uses the gauss At vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertyCodimOneChartHeightOnePrime.lean#L189-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertyCodimOneChartHeightOnePrime.lean#L189-L281

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_69.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightLeOneOfFlat
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
import Definitions.hex_32.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnOfPreimageMemSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_0c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPointStatement
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndepDenom
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_90.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussPt

theorem GlobalTheory.Desc.GaussPt.gaussAt_vert : ∀ (σ : Setup) (x : Sp σ.R) (z : (σ.C x).G.left), Vert (σ.C x).G.hom (σ.ρ x σ.f) z → GaussAt (GlobalTheory.Desc.cst (σ.C x).G.hom) ((σ.C x).G.hom z).asIdeal (σ.θ x) (σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z))) (regSet z) ∧ (σ.θ x) ⁻¹' (regSet z) = σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z)) := by sorry
