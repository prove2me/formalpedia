-- Prove2me | Theorems.hex_dc.hex_18.Thm_GlobalTheory_ShFam_GalCarry_parOf_sym
-- name    : GlobalTheory.ShFam.GalCarry.parOf_sym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:40:47.158117+00:00
-- url     : https://prove2.me/theorems/dc1875d1-d3eb-56b2-abc8-e8a544b95935
-- title:
--   Gal Carry: par Of sym
-- statement:
--   The Gal Carry construction uses the par Of sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistLevelModel.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistLevelModel.lean#L67-L84

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_19.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIsoStatement
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIsoStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIsoSymmStatement
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatementStatement
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPointRelationFieldExtStatement
import Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusComponentPointRelationStatement
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusPointRelationConverseStatement
import Definitions.hex_ac.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationValuationExtendsStatement
import Definitions.hex_8f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelationStatement
import Definitions.hex_7c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetricStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquationStatement
import Definitions.hex_4f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationExponentsStatement
import Definitions.hex_e5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegreesStatement
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLogPushforwardStatement
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationMetric
import Definitions.hex_5d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusDataStatement
import Definitions.hex_45.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullbackStatement
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundaryStatement
import Definitions.hex_a2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadiiStatement
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistLevelModel
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open AlgebraicGeometry Limits GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShFam.GalCarry.parOf_sym {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} (T : Tw Z)
    {R : Option ℝ} {w : Sym E →₀ ℤ} (hw : ∀ a ∈ w.support, a.2.1 = R) : parOf (w.mapDomain T.sym) = parOf w := by sorry
