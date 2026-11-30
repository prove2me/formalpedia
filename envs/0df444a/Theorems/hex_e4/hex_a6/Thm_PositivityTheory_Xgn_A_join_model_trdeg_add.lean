-- Prove2me | Theorems.hex_e4.hex_a6.Thm_PositivityTheory_Xgn_A_join_model_trdeg_add
-- name    : PositivityTheory.Xgn.A_join_model.trdeg_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:32.774604+00:00
-- url     : https://prove2.me/theorems/e4a68183-fc9d-5df6-a619-cc65499c30be
-- title:
--   A join model: trdeg add
-- statement:
--   The A join model construction uses the trdeg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/X_join_model.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/X_join_model.lean#L28-L60

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_9f.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinTwoModels
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_cf.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PAdjoinTrdegAdd
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_join_model
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]

theorem PositivityTheory.Xgn.A_join_model.trdeg_add (hinj : Function.Injective (algebraMap O Ω)) (F F' : Subfield Ω) (hle : F ≤ F')
    (hO : ∀ c : O, algebraMap O Ω c ∈ F) {r : ℕ} (t : Fin r → Ω) (hind : AlgebraicIndependent F t)
    (hmem : ∀ i, t i ∈ F') (halg : ∀ v ∈ F', IsAlgebraic (IntermediateField.adjoin F (Set.range t)) v) :
    Algebra.trdeg O (Algebra.adjoin O (F' : Set Ω)) =
      Algebra.trdeg O (Algebra.adjoin O (F : Set Ω)) + r := by sorry
