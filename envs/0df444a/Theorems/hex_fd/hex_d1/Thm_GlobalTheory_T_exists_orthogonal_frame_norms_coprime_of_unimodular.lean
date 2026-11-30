-- Prove2me | Theorems.hex_fd.hex_d1.Thm_GlobalTheory_T_exists_orthogonal_frame_norms_coprime_of_unimodular
-- name    : GlobalTheory.T.exists_orthogonal_frame_norms_coprime_of_unimodular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:46.368778+00:00
-- url     : https://prove2.me/theorems/fdd1033d-ffae-4821-ae31-ab1f0fc72bf3
-- title:
--   T: exists orthogonal frame norms coprime of unimodular
-- statement:
--   The T construction uses the exists orthogonal frame norms coprime of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement.lean#L8-L9

import Mathlib
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_orthogonal_frame_norms_coprime_of_unimodular : ∀ (q g : ℕ) (S : Setup g), q.Prime → S.Ok → ¬ q ∣ S.d → ∃ (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ), (∀ i, x i ∈ S.La) ∧ (∀ i j, beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0) ∧ ∀ i, 0 < a i ∧ Nat.Coprime (a i) q := by sorry
