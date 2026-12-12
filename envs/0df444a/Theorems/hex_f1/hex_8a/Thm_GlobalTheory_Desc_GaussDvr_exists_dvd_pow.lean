-- Prove2me | Theorems.hex_f1.hex_8a.Thm_GlobalTheory_Desc_GaussDvr_exists_dvd_pow
-- name    : GlobalTheory.Desc.GaussDvr.exists_dvd_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:12:13.04197+00:00
-- url     : https://prove2.me/theorems/f18abbaa-40c1-5c0b-873f-6914fd18350f
-- title:
--   Gauss Dvr: exists dvd pow
-- statement:
--   The Gauss Dvr construction uses the exists dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtHeightOneVerticalPoint.lean#L132-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtHeightOneVerticalPoint.lean#L132-L142

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_87.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertySemiAbelianFlatBaseChangeDvrStatement
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVertOfMem
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPoint
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussDvr

theorem GlobalTheory.Desc.GaussDvr.exists_dvd_pow {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] (hA : ringKrullDim A = 1) {b t : A}
    (hb : b ≠ 0) (ht : t ∈ maximalIdeal A) : ∃ n : ℕ, b ∣ t ^ n := by sorry
