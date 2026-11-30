-- Prove2me | Theorems.hex_e7.hex_24.Thm_P2M_GlobalTheory_IsoValConst_stalk___72fdeb2e9dc3
-- name    : P2M_GlobalTheory_IsoValConst_stalk___72fdeb2e9dc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:14.46881+00:00
-- url     : https://prove2.me/theorems/e7243b58-9a7c-5620-83d4-0faf37bd4518
-- title:
--   P2 M Global Theory Iso Val Const stalk   72fdeb2e9dc3: P2 M Global Theory Iso Val Const stalk   72fdeb2e9dc3
-- statement:
--   The P2 M Global Theory Iso Val Const stalk   72fdeb2e9dc3 construction uses the P2 M Global Theory Iso Val Const stalk   72fdeb2e9dc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LineBundleIsoValuesConstantOfSameCubeTheta.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LineBundleIsoValuesConstantOfSameCubeTheta.lean#L85-L86

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_2b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoValuesConstantOfSameCubeTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.IsoValConst
open GlobalTheory.TorusExt GlobalTheory.ArcTransport
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)

theorem P2M_GlobalTheory_IsoValConst_stalk___72fdeb2e9dc3 (x y u : N.A) : stalkUnits z (N.θ x y u) = thS D z ν.J (ν.eA x) (ν.eA y) (ν.eA u) := by sorry

alias «GlobalTheory».«IsoValConst».«stalk_θ» := P2M_GlobalTheory_IsoValConst_stalk___72fdeb2e9dc3
