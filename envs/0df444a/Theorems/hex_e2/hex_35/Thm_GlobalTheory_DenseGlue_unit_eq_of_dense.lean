-- Prove2me | Theorems.hex_e2.hex_35.Thm_GlobalTheory_DenseGlue_unit_eq_of_dense
-- name    : GlobalTheory.DenseGlue.unit_eq_of_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:46.340794+00:00
-- url     : https://prove2.me/theorems/e235d43e-adc6-4fb9-8f84-e1ce37b3f64d
-- title:
--   Dense Glue: unit eq of dense
-- statement:
--   The Dense Glue construction uses the unit eq of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L182-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L182-L193

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.unit_eq_of_dense {X P : Scheme.{0}} [IsLocallyNoetherian X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Flat p] {O : P.Opens} {s t : Γ(P, O)ˣ}
    (h : ∀ x ∈ O, x ∈ p ⁻¹ᵁ U → gm (𝟙 P) x O s = gm (𝟙 P) x O t) : s = t := by sorry
