-- Prove2me | Theorems.hex_f7.hex_61.Thm_GlobalTheory_PtExt_ChernContr_dl_mul
-- name    : GlobalTheory.PtExt.ChernContr.dl_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:24:21.009904+00:00
-- url     : https://prove2.me/theorems/f761e0c0-c885-5626-b176-83c9fa9b96cf
-- title:
--   Chern Contr: dl mul
-- statement:
--   The Chern Contr construction uses the dl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCocycleTangentContractionCohomologousTorsor.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCocycleTangentContractionCohomologousTorsor.lean#L22-L32

import Mathlib
import Definitions.hex_b5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocCocOf
import Definitions.hex_e8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProduct
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PreimageEqTopOfSurjective
import Definitions.hex_47.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.ChernContr
variable {R : Type} [CommRing R] {D D' : Type} [CommRing D] [CommRing D']

theorem GlobalTheory.PtExt.ChernContr.dl_mul (u u' : DualNumber D) (hu : IsUnit u.fst) (hu' : IsUnit u'.fst) :
    dl (u * u') = dl u + dl u' := by sorry
