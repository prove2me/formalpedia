-- Prove2me | Theorems.hex_fe.hex_07.Thm_GlobalTheory_Desc_ChartSpan_sp_inj
-- name    : GlobalTheory.Desc.ChartSpan.sp_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:10:56.488372+00:00
-- url     : https://prove2.me/theorems/fe0797b6-7107-5646-b11d-83d6c917d35c
-- title:
--   Chart Span: sp inj
-- statement:
--   The Chart Span construction uses the sp inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierMultipleGlobalSectionsChartEqSpan.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierMultipleGlobalSectionsChartEqSpan.lean#L24-L25

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrimeStatement
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCoeffSpanSetSectionsFlatBaseChangeNormalStatement
import Definitions.hex_50.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCartierMultipleChartIffRegularCodimOneStatement
import Definitions.hex_70.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsChartEqSpan
import Theorems.hex_e8.hex_ec.Thm_GlobalTheory_CoordChart_sp_inj
import Theorems.hex_c1.hex_a2.Thm_GlobalTheory_Desc_GaussDvr_sp_inj
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_SS_WeakNeronEx_sp_inj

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
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.ChartSpan

theorem GlobalTheory.Desc.ChartSpan.sp_inj {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g := by sorry
