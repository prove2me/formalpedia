-- Prove2me | Theorems.hex_f2.hex_48.Thm_GroundTheory_Global_coe_reductionTorsionHom_apply
-- name    : GroundTheory.Global.coe_reductionTorsionHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:33.938146+00:00
-- url     : https://prove2.me/theorems/f2485c5d-03a1-50cb-a2da-1c6e40e9f1c4
-- title:
--   Global: coe reduction Torsion Hom apply
-- statement:
--   The Global construction uses the coe reduction Torsion Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L149-L151

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]

theorem GroundTheory.Global.coe_reductionTorsionHom_apply (n : ℕ) (P : AddSubgroup.torsionBy (curveK K W).Point n) :
    (reductionTorsionHom K W n P : (curveRed W).Point) = reductionHom K W P := by sorry
