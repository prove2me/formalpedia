-- Prove2me | Theorems.hex_eb.hex_6f.Thm_UpperTheory_Reformulated_B_CompositionMem_comp_mem
-- name    : UpperTheory.Reformulated.B.CompositionMem.comp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:13.673903+00:00
-- url     : https://prove2.me/theorems/eb6f88e2-27f3-459f-9abc-6dd08e9271f9
-- title:
--   Composition Mem: comp mem
-- statement:
--   The Composition Mem construction uses the comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CompositionMem.lean#L3-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CompositionMem.lean#L3-L41

import Mathlib
import Definitions.hex_5a.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CompositionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CompositionMem.comp_mem :
    ∀ {M : Type} [inst : AddCommGroup M]
    [inst_1 : _root_.Module ℂ M] {ι : Type} (W : Module.End ℂ M) (μ : ι → ℂ),
    Function.Injective μ →
      ∀ (Y : Submodule ℂ M),
        (∀ y ∈ Y, (W : M → M) y ∈ Y) →
          ∀ (s : Finset ι) (x : ι → M),
            (∀ (j : ι), (W : M → M) (x j) = μ j • x j) → ∑ j ∈ s, x j ∈ Y → ∀ j ∈ s, x j ∈ Y := by sorry
