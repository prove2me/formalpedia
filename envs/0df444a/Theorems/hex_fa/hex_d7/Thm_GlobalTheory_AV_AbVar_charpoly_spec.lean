-- Prove2me | Theorems.hex_fa.hex_d7.Thm_GlobalTheory_AV_AbVar_charpoly_spec
-- name    : GlobalTheory.AV.AbVar.charpoly_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:23.518847+00:00
-- url     : https://prove2.me/theorems/fad7f759-e4ff-5b1a-ac66-0c1a36b18bd5
-- title:
--   Ab Var: charpoly spec
-- statement:
--   The Ab Var construction uses the charpoly spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyEndCharpolySpec.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyEndCharpolySpec.lean#L70-L72

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_d8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicRatCharPolyAbelianVarietyStatement
import Definitions.hex_8e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDegreePolynomialMapEqCharpolyRatioStatement
import Definitions.hex_d4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharpolyOfMonicIntegralAnnihilatorStatement
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFiniteFreeFinrankLeFourMulDimStatement
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.charpoly_spec : ∀ (K : Type) [Field K] (A : AbVar K) (f : End A),
    IsCharpoly f (charpoly f) ∧ ∀ P, IsCharpoly f P → P = charpoly f := by sorry
