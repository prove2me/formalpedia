-- Prove2me | Theorems.hex_f4.hex_18.Thm_GlobalTheory_PlaceDatum_exists_nsmul_mem_latO
-- name    : GlobalTheory.PlaceDatum.exists_nsmul_mem_latO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:04.85444+00:00
-- url     : https://prove2.me/theorems/f418a5e8-dd47-57be-a0a6-4e46a92a348f
-- title:
--   Place Datum: exists nsmul mem lat O
-- statement:
--   The Place Datum construction uses the exists nsmul mem lat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMulEqZeroOfOrthogonal.lean#L399-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMulEqZeroOfOrthogonal.lean#L399-L419

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceDatum
open GlobalTheory.PlaceModel
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.PlaceDatum.exists_nsmul_mem_latO (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) :
    ∃ K : ℕ, 0 < K ∧ ∀ t : WO S T, t.map (infPart D) = 0 →
      (∀ i j, toEAf D (t i j) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) →
      K • t ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := by sorry
