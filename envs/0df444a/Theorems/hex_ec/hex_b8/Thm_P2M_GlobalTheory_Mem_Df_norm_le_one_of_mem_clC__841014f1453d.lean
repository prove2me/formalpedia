-- Prove2me | Theorems.hex_ec.hex_b8.Thm_P2M_GlobalTheory_Mem_Df_norm_le_one_of_mem_clC__841014f1453d
-- name    : P2M_GlobalTheory_Mem_Df_norm_le_one_of_mem_clC__841014f1453d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:19:14.323567+00:00
-- url     : https://prove2.me/theorems/ecb8bb67-7b31-555f-aee2-910b21be8450
-- title:
--   P2 M Global Theory Mem Df norm le one of mem cl C  841014f1453d: P2 M Global Theory Mem Df norm le one of mem cl C  841014f1453d
-- statement:
--   The P2 M Global Theory Mem Df norm le one of mem cl C  841014f1453d construction uses the P2 M Global Theory Mem Df norm le one of mem cl C  841014f1453d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormLeOneOfMemClC.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormLeOneOfMemClC.lean#L20-L25

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingsCharactersClassGroupsStatement
import Definitions.hex_73.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegers
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormLeOneOfMemClC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
open Formalism.L2.TwC

theorem P2M_GlobalTheory_Mem_Df_norm_le_one_of_mem_clC__841014f1453d (l : ℕ) [Fact l.Prime] (F : IntermediateField ℚ_[l] (PadicAlgCl l)) {z : ℂ_[l]}
    (hz : z ∈ clC l F) : ‖z‖ ≤ 1 := by sorry

alias «GlobalTheory».«Mem».«Df».«norm_le_one_of_mem_clC'» := P2M_GlobalTheory_Mem_Df_norm_le_one_of_mem_clC__841014f1453d
