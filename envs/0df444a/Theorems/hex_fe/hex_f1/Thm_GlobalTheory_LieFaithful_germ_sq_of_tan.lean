-- Prove2me | Theorems.hex_fe.hex_f1.Thm_GlobalTheory_LieFaithful_germ_sq_of_tan
-- name    : GlobalTheory.LieFaithful.germ_sq_of_tan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:47:04.23579+00:00
-- url     : https://prove2.me/theorems/fef1d6b1-4742-56b9-8f31-5fc9ec549bb4
-- title:
--   Lie Faithful: germ sq of tan
-- statement:
--   The Lie Faithful construction uses the germ sq of tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeHomEqOfTangentEq.lean#L124-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeHomEqOfTangentEq.lean#L124-L137

import Mathlib
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfTangentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k : Type} [Field k]
attribute [local instance] germAlg

theorem GlobalTheory.LieFaithful.germ_sq_of_tan {G H : Over (Sp k)} [GrpObj G] [GrpObj H] (g : G ⟶ H) (ψ : Germ H ⟶ Germ G)
    (hψ : Spec.map ψ ≫ germMap H = germMap G ≫ g.left)
    (hg : ∀ v : overAt (𝟙 (Sp k)) (DualNumber k) ⟶ G, smT (𝟙 (Sp k)) 0 v = 1 → v ≫ g = 1) (x : Germ H)
    (hx : x ∈ maximalIdeal (Germ H)) : ψ.hom x ∈ maximalIdeal (Germ G) ^ 2 := by sorry
