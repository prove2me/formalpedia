-- Prove2me | Theorems.hex_ff.hex_6e.Thm_GlobalTheory_DiagAH_conj_eq_of_totallyReal
-- name    : GlobalTheory.DiagAH.conj_eq_of_totallyReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:06.165279+00:00
-- url     : https://prove2.me/theorems/ff6ecb3e-24f8-5f06-ac0b-272fbaa34d57
-- title:
--   Diag AH: conj eq of totally Real
-- statement:
--   The Diag AH construction uses the conj eq of totally Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalFrameStatement.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalFrameStatement.lean#L22-L26

import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_2c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformizationStatement
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertRealMultiplicationStatement
import Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagAH

theorem GlobalTheory.DiagAH.conj_eq_of_totallyReal {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (φ : F →+* ℂ) (x : F) :
    starRingEnd ℂ (φ x) = φ x := by sorry
