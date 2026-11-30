-- Prove2me | Theorems.hex_e3.hex_e7.Thm_GlobalTheory_LBC_Model_det_galAct
-- name    : GlobalTheory.LBC.Model.det_galAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:26.163257+00:00
-- url     : https://prove2.me/theorems/e3e75b00-89b7-5bd6-a010-5e594fb0b8e9
-- title:
--   Model: det gal Act
-- statement:
--   The Model construction uses the det gal Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L53-L55

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
omit [FiniteDimensional k k'] [IsGalois k k']

theorem GlobalTheory.LBC.Model.det_galAct (s : k' ≃ₐ[k] k') {n : ℕ} (g : GL (Fin n) k') :
    (galAct s n g : Matrix (Fin n) (Fin n) k').det = s (g : Matrix (Fin n) (Fin n) k').det := by sorry
