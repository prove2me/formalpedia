-- Prove2me | Theorems.hex_fc.hex_d5.Thm_GlobalTheory_Cusp_mapVec_mem
-- name    : GlobalTheory.Cusp.mapVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:16:31.890134+00:00
-- url     : https://prove2.me/theorems/fcd538e9-0da4-5ce5-830f-bd6b7824c17d
-- title:
--   Cusp: map Vec mem
-- statement:
--   The Cusp construction uses the map Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L122-L127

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
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]
variable {R} {R' : Type} [CommRing R'] [Algebra F R']

theorem GlobalTheory.Cusp.mapVec_mem (φ : R →ₐ[F] R') {W : Submodule E V.V} {y : Fin V.rank → R ⊗[F] E}
    (hy : y ∈ extSub (F := F) V R W) : mapVec V φ y ∈ extSub (F := F) V R' W := by sorry
