-- Prove2me | Theorems.hex_f0.hex_04.Thm_GlobalTheory_T_isogeny_degree_of_fibre_rank
-- name    : GlobalTheory.T.isogeny_degree_of_fibre_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:44:34.350469+00:00
-- url     : https://prove2.me/theorems/f004da31-ef23-52e0-9a79-a61f9b57f84d
-- title:
--   T: isogeny degree of fibre rank
-- statement:
--   The T construction uses the isogeny degree of fibre rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyDegreeOfFibreRank.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyDegreeOfFibreRank.lean#L10-L14

import Mathlib
import Definitions.hex_00.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProdOfAddGroups
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_e5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeOfFibreRank
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isogeny_degree_of_fibre_rank : ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Over (Sp k)) [GrpObj A], IsAbelianScheme A →
    ∀ (φ : A ⟶ A), IsMonHom φ → IsFinite φ.left → ∀ d : ℕ,
    φ.left.finrank ((1 : Over.mk (𝟙 (Sp k)) ⟶ A).left (IsLocalRing.closedPoint k)) = d →
    GlobalTheory.IwLevel.IsIsogDeg φ d := by sorry
