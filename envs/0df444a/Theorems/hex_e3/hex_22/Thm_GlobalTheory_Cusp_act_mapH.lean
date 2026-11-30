-- Prove2me | Theorems.hex_e3.hex_22.Thm_GlobalTheory_Cusp_act_mapH
-- name    : GlobalTheory.Cusp.act_mapH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:14:09.439888+00:00
-- url     : https://prove2.me/theorems/e3222721-e27c-5fe0-926f-53369d9e0a79
-- title:
--   Cusp: act map H
-- statement:
--   The Cusp construction uses the act map H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L278-L280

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
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
variable {R' : Type} [CommRing R'] [Algebra F R']

theorem GlobalTheory.Cusp.act_mapH (φ : R →ₐ[F] R') (g : HA R hc.sig V.gram) (y : Fin V.rank → R ⊗[F] E) :
    act hc V (mapH hc.sig V.gram φ g) (mapVec V φ y) = mapVec V φ (act hc V g y) := by sorry
