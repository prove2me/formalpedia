-- Prove2me | Theorems.hex_ed.hex_27.Thm_GlobalTheory_EtC_ArtCoh_ht_subsingleton_pi
-- name    : GlobalTheory.EtC.ArtCoh.ht_subsingleton_pi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:39:59.814382+00:00
-- url     : https://prove2.me/theorems/ed27e492-7ddb-580c-b0f7-26bdee3e7953
-- title:
--   Art Coh: ht subsingleton pi
-- statement:
--   The Art Coh construction uses the ht subsingleton pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionToSiegelDomain.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionToSiegelDomain.lean#L42-L57

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionToSiegelDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ArtCoh

theorem GlobalTheory.EtC.ArtCoh.ht_subsingleton_pi (q : ℕ) (n i : ℤ) (ι : Type) [Finite ι] : ∀ (R : ι → Type) [∀ j, CommRing (R j)],
    (∀ j, Subsingleton (Ht q (sp (R j)) n i)) → Subsingleton (Ht q (sp (∀ j, R j)) n i) := by sorry
