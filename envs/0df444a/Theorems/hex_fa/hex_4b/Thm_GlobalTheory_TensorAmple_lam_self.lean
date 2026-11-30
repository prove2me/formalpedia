-- Prove2me | Theorems.hex_fa.hex_4b.Thm_GlobalTheory_TensorAmple_lam_self
-- name    : GlobalTheory.TensorAmple.lam_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:55:38.979014+00:00
-- url     : https://prove2.me/theorems/fa4b78b7-e037-5ea8-894e-eca7905bfe08
-- title:
--   Tensor Ample: lam self
-- statement:
--   The Tensor Ample construction uses the lam self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsLeftInverse.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsLeftInverse.lean#L43-L56

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLbHermitian
import Definitions.hex_03.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplitStatement
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.TensorAmple
open GlobalTheory.CechPic GlobalTheory.HermTensorLB

theorem GlobalTheory.TensorAmple.lam_self (laws : Out.Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : Out.PolAV S) {T : Over S}
    (x : T ⟶ P.A) : lam (cls P.L P.isLB) x x = 2 • pull x.left (cls P.L P.isLB) := by sorry
