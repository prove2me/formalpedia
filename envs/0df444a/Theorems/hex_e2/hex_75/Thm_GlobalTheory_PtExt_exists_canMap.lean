-- Prove2me | Theorems.hex_e2.hex_75.Thm_GlobalTheory_PtExt_exists_canMap
-- name    : GlobalTheory.PtExt.exists_canMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:00:54.486177+00:00
-- url     : https://prove2.me/theorems/e27569c3-3a5c-5884-b8a9-2aec24546051
-- title:
--   Pt Ext: exists can Map
-- statement:
--   The Pt Ext construction uses the exists can Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCanonicalMapPrimitiveDeRhamRigExt.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCanonicalMapPrimitiveDeRhamRigExt.lean#L54-L56

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetrStatement
import Definitions.hex_3d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoVariablesResCocycleEqStatement
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPrimitiveDeRhamTorsionTowerPresentationStatement
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionDeRhamClassAddSmulStatement
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerPresentationCotangentPullbackResRigiStatement
import Definitions.hex_65.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionOfDeRhamClassUniqueStatement
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCanonicalMapPrimitiveDeRhamRigExt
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
noncomputable section

theorem GlobalTheory.PtExt.exists_canMap : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R)
    (t : G.TorsionTower A), IsAbelianScheme A → ∃ L : primDR A →ₗ[R] G.RigExt, ∀ c x, IsCan t c x ↔ L c = x := by sorry
