-- Prove2me | Theorems.hex_e1.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_GenFlag_closure_genField
-- name    : GlobalTheory.CompanionTheory.Ar.GenFlag.closure_genField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:39:04.025921+00:00
-- url     : https://prove2.me/theorems/e1501808-fc81-52ae-9615-fb5dac749b19
-- title:
--   Gen Flag: closure gen Field
-- statement:
--   The Gen Flag construction uses the closure gen Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptGoodReductionDegree.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptGoodReductionDegree.lean#L43-L64

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_08.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsJoinModelDominatesStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_b5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFieldExtensionStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_49.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAdjoinVarsFieldStatement
import Definitions.hex_3b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChangeStatement
import Definitions.hex_db.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstantsGenericPointStatement
import Definitions.hex_f0.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsCompatibleGenericStatement
import Definitions.hex_b2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtensionStatement
import Definitions.hex_25.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptGoodReductionDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenFlag
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.GenFlag.closure_genField (Ω : Type) [Field Ω] {I : Type} :
    Subfield.closure (Set.range (algebraMap Ω (FractionRing (MvPolynomial I Ω))) ∪
      {a | ∃ l l' : Option I, a = (l.elim 1 fun q => algebraMap (MvPolynomial I Ω) _ (MvPolynomial.X q)) /
        (l'.elim 1 fun q => algebraMap (MvPolynomial I Ω) _ (MvPolynomial.X q))}) = ⊤ := by sorry
