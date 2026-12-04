-- Prove2me | Theorems.hex_ea.hex_1f.Thm_P2M_GlobalTheory_Hk3_HoweG_mem_GLint_of_entries__71e93f6ca183
-- name    : P2M_GlobalTheory_Hk3_HoweG_mem_GLint_of_entries__71e93f6ca183
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:41.894797+00:00
-- url     : https://prove2.me/theorems/ea1faea8-8c9f-51b6-a0f7-379404fd5ffd
-- title:
--   P2 M Global Theory Hk3 Howe G mem GLint of entries  71e93f6ca183: P2 M Global Theory Hk3 Howe G mem GLint of entries  71e93f6ca183
-- statement:
--   The P2 M Global Theory Hk3 Howe G mem GLint of entries  71e93f6ca183 construction uses the P2 M Global Theory Hk3 Howe G mem GLint of entries  71e93f6ca183 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualLatticeEqUnitaryMulIntegralGL.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualLatticeEqUnitaryMulIntegralGL.lean#L12-L21

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_31.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalSubgroupContainingHyperspecialEqTopUnramif
import Definitions.hex_53.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG

theorem P2M_GlobalTheory_Hk3_HoweG_mem_GLint_of_entries__71e93f6ca183 {L : Type} [Field L] {n : ℕ} (O : Subring L) (g : GL (Fin n) L)
    (h1 : ∀ i j, (g : Matrix (Fin n) (Fin n) L) i j ∈ O)
    (h2 : ∀ i j, ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ O) : g ∈ Formalism.UG.GLint (Fin n) O := by sorry

alias «GlobalTheory».«Hk3».«HoweG».«mem_GLint_of_entries'» := P2M_GlobalTheory_Hk3_HoweG_mem_GLint_of_entries__71e93f6ca183
