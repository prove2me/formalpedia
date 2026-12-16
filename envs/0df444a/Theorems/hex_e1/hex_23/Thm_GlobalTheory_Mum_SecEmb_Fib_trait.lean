-- Prove2me | Theorems.hex_e1.hex_23.Thm_GlobalTheory_Mum_SecEmb_Fib_trait
-- name    : GlobalTheory.Mum.SecEmb.Fib.trait
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:04:16.782485+00:00
-- url     : https://prove2.me/theorems/e1239b4c-e805-5c75-b2b9-36effd287a2d
-- title:
--   Fib: trait
-- statement:
--   The Fib construction uses the trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToProjSecPullSecPull.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToProjSecPullSecPull.lean#L19-L23

import Mathlib
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_ff.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteTraitOverClosedPointModificationStatement
import Definitions.hex_bf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFieldOfFieldPointsSamePointStatement
import Definitions.hex_08.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupFibreBaseChangeCommonFieldIsoStatement
import Definitions.hex_7f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismToProjSpaceSectionPullbackCompStatement
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullSecPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecEmb GlobalTheory.Mum.SecEmb.Fib

theorem GlobalTheory.Mum.SecEmb.Fib.trait (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (M : Modif R) (x₀ : M.S)
    (hx : M.π x₀ = closedPoint R) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (φ : R →+* W) (ξ : Sp W ⟶ M.S),
      GlobalTheory.LN.CDvr W ∧ Function.Injective φ ∧ IsLocalHom φ ∧ ξ ≫ M.π = spMap φ ∧ ξ (closedPoint W) = x₀ := by sorry
