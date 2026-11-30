-- Prove2me | Theorems.hex_e0.hex_36.Thm_GlobalTheory_PsChar_exists_ssRep
-- name    : GlobalTheory.PsChar.exists_ssRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:12:01.555224+00:00
-- url     : https://prove2.me/theorems/e036abac-c040-4354-846d-e4d430f0b17d
-- title:
--   Ps Char: exists ss Rep
-- statement:
--   The Ps Char construction uses the exists ss Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteSemisimple.lean#L64-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteSemisimple.lean#L64-L145

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyHamilton
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterApplyIdempotentNatLeStatement
import Definitions.hex_51.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotentStatement
import Definitions.hex_44.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIdeStatement
import Definitions.hex_ea.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemisimpleRepOfIsSemisimpleRingRangeStatement
import Definitions.hex_81.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralLinearFormPiMatrixEqSumTraceStatement
import Definitions.hex_57.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgHomTraceEqSumMultTraceStatement
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.exists_ssRep (Γ k : Type) [Group Γ] [Field k] [CharZero k] [IsAlgClosed k] (d : ℕ)
    (T : Γ → k) (hT : IsPsChar d T) :
    ∃ r : Γ →* GL (Fin d) k, IsSSRep r ∧
      ∀ g, ((r g : GL (Fin d) k) : Matrix (Fin d) (Fin d) k).trace = T g := by sorry
