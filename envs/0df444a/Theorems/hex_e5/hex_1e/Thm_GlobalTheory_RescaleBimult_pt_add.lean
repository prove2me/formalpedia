-- Prove2me | Theorems.hex_e5.hex_1e.Thm_GlobalTheory_RescaleBimult_pt_add
-- name    : GlobalTheory.RescaleBimult.pt_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:34:54.323844+00:00
-- url     : https://prove2.me/theorems/e51e7f30-e948-568b-9c7e-474ff3413390
-- title:
--   Rescale Bimult: pt add
-- statement:
--   The Rescale Bimult construction uses the pt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L20-L22

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleTrivialization
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExists
import Theorems.hex_fd.hex_bb.Thm_GlobalTheory_CompRat_Acts_pt_add
import Theorems.hex_bf.hex_65.Thm_GlobalTheory_TanMod_TanSp_pt_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.RescaleBimult
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.RescaleBimult.pt_add (D : DegPre R) (a b : D.X) :
    toUnit (TK R) ≫ D.c (a + b) = (toUnit (TK R) ≫ D.c a) * (toUnit (TK R) ≫ D.c b) := by sorry
