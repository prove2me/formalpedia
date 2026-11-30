-- Prove2me | Theorems.hex_e4.hex_5e.Thm_GlobalTheory_T_section_inverse_into_slice
-- name    : GlobalTheory.T.section_inverse_into_slice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:57:52.05225+00:00
-- url     : https://prove2.me/theorems/e45e6ebf-f9ae-4cea-a744-0fa03caa61c9
-- title:
--   T: section inverse into slice
-- statement:
--   The T construction uses the section inverse into slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionInverseIntoSliceStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionInverseIntoSliceStatement.lean#L8-L10

import Mathlib
import Definitions.hex_db.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionInverseIntoSlice
import Mathlib
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmAOneApply
import Definitions.hex_3a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionInverseIntoSliceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SmGL GlobalTheory.WeilM GlobalTheory.RankFibre GlobalTheory.SplitWeil GlobalTheory.RankFibreKer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.section_inverse_into_slice : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a d : ℕ) (Y : Matrix (Fin a) (Fin d) k) (J : Fin a ↪ Fin d), IsFirstMax Y J →
    ((sec Y)⁻¹).val * Y ∈ slice k a d := by sorry
