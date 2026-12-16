-- Prove2me | Theorems.hex_fc.hex_68.Thm_GlobalTheory_MBLow_ThetaOfJet_ptSecT_left
-- name    : GlobalTheory.MBLow.ThetaOfJet.ptSecT_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:41:36.963202+00:00
-- url     : https://prove2.me/theorems/fc6842e7-76fc-5138-9a0b-9f2e8dbe806b
-- title:
--   Theta Of Jet: pt Sec T left
-- statement:
--   The Theta Of Jet construction uses the pt Sec T left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaPtOfThetaConstantsAndFirstJets.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaPtOfThetaConstantsAndFirstJets.lean#L37-L42

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
import Definitions.hex_8d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGenSecIffFibres
import Definitions.hex_3c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaMulRegularAndUnitAlongTorsion
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsChangeSectionBasis
import Definitions.hex_64.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSectionFirstPower
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPtOfThetaConstantsAndFirstJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.ThetaOfJet
open GlobalTheory.MBLow.JetUniq

theorem GlobalTheory.MBLow.ThetaOfJet.ptSecT_left {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] (z : baseOver (Sp R) ⟶ A) :
    (ptSecT A z).left = z.left ≫ toProd A := by sorry
