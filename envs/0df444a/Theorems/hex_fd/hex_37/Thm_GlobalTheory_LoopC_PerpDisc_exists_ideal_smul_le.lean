-- Prove2me | Theorems.hex_fd.hex_37.Thm_GlobalTheory_LoopC_PerpDisc_exists_ideal_smul_le
-- name    : GlobalTheory.LoopC.PerpDisc.exists_ideal_smul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:37:58.64317+00:00
-- url     : https://prove2.me/theorems/fd37d8df-3f34-5fe6-8382-bdea443766b4
-- title:
--   Perp Disc: exists ideal smul le
-- statement:
--   The Perp Disc construction uses the exists ideal smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L70-L78

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanInfEq
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpDisc
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LoopC.PerpDisc.exists_ideal_smul_le {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (A B : Submodule (𝓞 K) V)
    (h : 1 ≤ Nat.card (A ⧸ B.comap A.subtype)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ Ideal.absNorm I ≤ Nat.card (A ⧸ B.comap A.subtype) ∧ I • A ≤ B := by sorry
