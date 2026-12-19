-- Prove2me | Theorems.hex_ef.hex_40.Thm_UpperTheory_V_Cu_RankFourHodgeWeights_flg_eq
-- name    : UpperTheory.V.Cu.RankFourHodgeWeights.flg_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:43:56.593625+00:00
-- url     : https://prove2.me/theorems/ef406280-a55a-5550-9784-28ea33092db0
-- title:
--   Rank Four Hodge Weights: flg eq
-- statement:
--   The Rank Four Hodge Weights construction uses the flg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L16-L18

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_5e.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_HyperbolicOrthogonalEntrySqSubSqEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourHodgeWeights
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Cu.RankFourHodgeWeights.flg_eq (x σ : R) : flg x σ = !![1, 0, 0, 0; σ, 1, 0, 0; -(x * σ), -x, 1, 0; x, 0, -σ, 1] := by sorry
