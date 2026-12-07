-- Prove2me | Theorems.hex_ec.hex_d1.Thm_GlobalTheory_DelGlob_Inh_gInd_twist
-- name    : GlobalTheory.DelGlob.Inh.gInd_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:45.669994+00:00
-- url     : https://prove2.me/theorems/ecd16fac-6283-5403-af32-92adf5b0400a
-- title:
--   Inh: g Ind twist
-- statement:
--   The Inh construction uses the g Ind twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L311-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L311-L320

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra k L] [IsScalarTower k L Ω]
omit [NumberField L] [IsAlgClosure L Ω]

theorem GlobalTheory.DelGlob.Inh.gInd_twist (χ : G L Ω →* ℂˣ) (ξ : G k Ω →* ℂˣ) (σ : G k Ω) :
    gInd k (χ * ξ.comp (resG k L Ω)) σ = ξ σ * gInd k χ σ := by sorry
