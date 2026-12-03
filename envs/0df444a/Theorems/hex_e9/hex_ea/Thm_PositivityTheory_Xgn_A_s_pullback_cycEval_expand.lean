-- Prove2me | Theorems.hex_e9.hex_ea.Thm_PositivityTheory_Xgn_A_s_pullback_cycEval_expand
-- name    : PositivityTheory.Xgn.A_s_pullback.cycEval_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:42:35.50216+00:00
-- url     : https://prove2.me/theorems/e9ea12c1-8352-5be1-a485-11a251ee9360
-- title:
--   A s pullback: cyc Eval expand
-- statement:
--   The A s pullback construction uses the cyc Eval expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSPullback.lean#L41-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSPullback.lean#L41-L82

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Definitions.hex_50.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiProjectivePrimeIntersectionStatement
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mcIdeal joinCoord bcCoord pullDeg liftVar fnField modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type} [DecidableEq K] {ι : K → Type}

theorem PositivityTheory.Xgn.A_s_pullback.cycEval_expand [Fintype K] [∀ k, Fintype (ι k)] (ϖ : O) (P : Ideal (MRing ι O))
    (f g : MRing ι O) (hv : ∀ W, ratDiv P f g W ≠ 0 → (C ϖ : MRing ι O) ∈ W)
    {σ : Type} (cls : σ → K → ℤ) (H : MvPolynomial σ ℤ) (Q : List (K → ℤ)) :
    cycEval (fun W => classNum cls H Q W) (ratDiv P f g) =
      ∑ μ ∈ H.support, H.coeff μ *
        (vertEval ϖ P f (classList cls μ ++ Q) - vertEval ϖ P g (classList cls μ ++ Q)) := by sorry
