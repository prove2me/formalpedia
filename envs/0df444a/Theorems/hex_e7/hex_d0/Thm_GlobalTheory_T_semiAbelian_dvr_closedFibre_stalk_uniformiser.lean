-- Prove2me | Theorems.hex_e7.hex_d0.Thm_GlobalTheory_T_semiAbelian_dvr_closedFibre_stalk_uniformiser
-- name    : GlobalTheory.T.semiAbelian_dvr_closedFibre_stalk_uniformiser
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:13.036684+00:00
-- url     : https://prove2.me/theorems/e7d0e094-25e0-5e6c-b915-7363f30dde82
-- title:
--   T: semi Abelian dvr closed Fibre stalk uniformiser
-- statement:
--   The T construction uses the semi Abelian dvr closed Fibre stalk uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDvrClosedFibreStalkUniformiserStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDvrClosedFibreStalkUniformiserStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDvrClosedFibreStalkUniformiser
import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_2a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDvrClosedFibreStalkUniformiserStatement
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semiAbelian_dvr_closedFibre_stalk_uniformiser : ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (H : Over (Sp T)) [GrpObj H] [IsIntegral H.left], IsSemiAbelian H → ∀ y : H.left, H.hom y = closedPoint T → ringKrullDim (H.left.presheaf.stalk y) = 1 → ∀ ϖ : T, maximalIdeal T = Ideal.span {ϖ} → GlobalTheory.Desc.cst H.hom ϖ ≠ 0 ∧ ∀ u : H.left.functionField, u ≠ 0 → ∃ (k : ℤ) (w : H.left.functionField), GlobalTheory.Cartier.UnitAt y w ∧ u = GlobalTheory.Desc.cst H.hom ϖ ^ k * w := by sorry
