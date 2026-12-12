-- Prove2me | Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Mum_ClosureDescent_Fib_exists
-- name    : GlobalTheory.Mum.ClosureDescent.Fib.exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:15:15.431253+00:00
-- url     : https://prove2.me/theorems/e1e13c16-900d-541c-8875-26a808f00c41
-- title:
--   Fib: exists
-- statement:
--   The Fib construction uses the exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L40-L41

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExt
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExt
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosureDescent
open GlobalTheory.ThetaDescent
variable {K K' K'' : Type} [CommRing K] [CommRing K'] [CommRing K'']

theorem GlobalTheory.Mum.ClosureDescent.Fib.exists (A : PolAV (Sp K)) (f : K →+* K') : ∃ (A' : PolAV (Sp K')) (a : A'.A.left ⟶ A.A.left), Fib A' A f a := by sorry
