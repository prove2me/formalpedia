-- Prove2me | Theorems.hex_f5.hex_01.Thm_GlobalTheory_T_exists_linear_canonical_map_primitiveDeRham_rigExt
-- name    : GlobalTheory.T.exists_linear_canonical_map_primitiveDeRham_rigExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:05.297792+00:00
-- url     : https://prove2.me/theorems/f501593b-0bdc-51ec-969d-37b3c54301fb
-- title:
--   T: exists linear canonical map primitive De Rham rig Ext
-- statement:
--   The T construction uses the exists linear canonical map primitive De Rham rig Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCanonicalMapPrimitiveDeRhamRigExtStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCanonicalMapPrimitiveDeRhamRigExtStatement.lean#L10-L11

import Mathlib
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCanonicalMapPrimitiveDeRhamRigExt
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_16.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCanonicalMapPrimitiveDeRhamRigExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_linear_canonical_map_primitiveDeRham_rigExt : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R) (t : G.TorsionTower A), IsAbelianScheme A → ∃ L : primDR A →ₗ[R] G.RigExt, ∀ c x, IsCan t c x ↔ L c = x := by sorry
