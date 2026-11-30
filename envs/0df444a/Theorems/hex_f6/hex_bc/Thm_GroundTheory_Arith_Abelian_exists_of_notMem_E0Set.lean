-- Prove2me | Theorems.hex_f6.hex_bc.Thm_GroundTheory_Arith_Abelian_exists_of_notMem_E0Set
-- name    : GroundTheory.Arith.Abelian.exists_of_notMem_E0Set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:34.39734+00:00
-- url     : https://prove2.me/theorems/f6bc0db2-c299-4a06-83f7-315fe7ff2e73
-- title:
--   Abelian: exists of not Mem E0 Set
-- statement:
--   The Abelian construction uses the exists of not Mem E0 Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L219-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L219-L225

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.exists_of_notMem_E0Set (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ∣ W.a₆)
    {P : (curveK K W).Point} (hP : P ∉ E0Set K W) :
    ∃ (x y : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)), P = .some _ _ h ∧
      W.toAffine.Equation x y ∧ π ∣ x ∧ π ∣ y := by sorry
