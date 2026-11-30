-- Prove2me | Theorems.hex_ef.hex_9a.Thm_GlobalTheory_IsotypicMap_exists_leftInverse
-- name    : GlobalTheory.IsotypicMap.exists_leftInverse
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:23.740126+00:00
-- url     : https://prove2.me/theorems/ef9a96ec-feff-547c-ba4a-8543f145a345
-- title:
--   Isotypic Map: exists left Inverse
-- statement:
--   The Isotypic Map construction uses the exists left Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfNeZeroMapIsotypicSumOfCopies.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfNeZeroMapIsotypicSumOfCopies.lean#L26-L32

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_9a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfNeZeroMapIsotypicSumOfCopies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open GlobalTheory GlobalTheory.IsotypicMap
open Representation
variable {H V V' W : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.IsotypicMap.exists_leftInverse [Finite H] {τ : Representation ℂ H V} {ρ : Representation ℂ H W}
    (f : IntertwiningMap ρ τ) (hf : Function.Injective f) :
    ∃ s : IntertwiningMap τ ρ, ∀ w, s (f w) = w := by sorry
