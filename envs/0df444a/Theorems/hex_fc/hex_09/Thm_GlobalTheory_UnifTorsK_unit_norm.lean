-- Prove2me | Theorems.hex_fc.hex_09.Thm_GlobalTheory_UnifTorsK_unit_norm
-- name    : GlobalTheory.UnifTorsK.unit_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:04:57.612003+00:00
-- url     : https://prove2.me/theorems/fc09112c-b27f-5c9c-bcef-ea694928bf3c
-- title:
--   Unif Tors K: unit norm
-- statement:
--   The Unif Tors K construction uses the unit norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeIsoOfTwoPadicAlgClUniformisations.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeIsoOfTwoPadicAlgClUniformisations.lean#L45-L59

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastMore
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormPsiPullLocalRingsOfIntegersStatement
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiNormIff
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonCompleteDvrPadicAlgClosureUnitBallsStatement
import Definitions.hex_af.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianIsoDescendsFromAlgebraicExtensioStatement
import Definitions.hex_ff.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPointLiftsThroughIntermediatePulStatement
import Definitions.hex_fb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianRelDimEqOfGrpPullbackFieldStatement
import Definitions.hex_47.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationMovesAlongDvrInjectionGivenFibreStatement
import Definitions.hex_3d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiCoordinateNormChartEqCoordinateNormPadicDVRStatement
import Definitions.hex_d0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiCoordinateNormInvariantDegDataPullbackStatement
import Definitions.hex_53.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisations
import Theorems.hex_d8.hex_03.Thm_Formalism_FN_unit_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_GeneratorLaw_unit_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifTorsK

theorem GlobalTheory.UnifTorsK.unit_norm (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [IsDomain W] [Algebra (FractionRing W) (PadicAlgCl p)]
    (hn : ∀ x : FractionRing W, ‖algebraMap _ (PadicAlgCl p) x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap W (FractionRing W)))
    {r r' : W} (h : Associated r r') :
    ‖algebraMap (FractionRing W) (PadicAlgCl p) (algebraMap W _ r)‖ =
      ‖algebraMap (FractionRing W) (PadicAlgCl p) (algebraMap W _ r')‖ := by sorry
