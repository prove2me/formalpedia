-- Prove2me | Theorems.hex_dc.hex_49.Thm_GlobalTheory_Cusp_act_diagH
-- name    : GlobalTheory.Cusp.act_diagH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:14:18.175005+00:00
-- url     : https://prove2.me/theorems/dc49982a-7ed7-5ac2-94e5-635bb035500e
-- title:
--   Cusp: act diag H
-- statement:
--   The Cusp construction uses the act diag H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L367-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L367-L370

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : CMData F E) (V : HSpace E)
variable {hc V} (R : Type) [CommRing R] [Algebra F R] {A B W : Submodule E V.V} {γ : GRat hc V}

theorem GlobalTheory.Cusp.act_diagH (γ : GRat hc V) (x : V.V) :
    act hc V (diagH hc.sig V.gram R γ) (coordR V R x) = coordR V R (ratAct hc V γ x) := by sorry
