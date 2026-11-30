-- Prove2me | Theorems.hex_ec.hex_7f.Thm_UpperTheory_V_AlgebraTools_ord_ext
-- name    : UpperTheory.V.AlgebraTools.ord_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:31.466506+00:00
-- url     : https://prove2.me/theorems/ec7fc13b-4c84-43d2-b5be-ee6daeedd6bb
-- title:
--   Algebra Tools: ord ext
-- statement:
--   The Algebra Tools construction uses the ord ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/OrdExt.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/OrdExt.lean#L5-L23

import Mathlib
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrdExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.ord_ext :
    ∀ {R Γ E : Type} [CommRing R] [Monoid Γ] [Ring E] [Algebra R E] {n : ℕ} (r : Γ →* E) (ψ : Fin n → Γ →* R), (∀ g : Fin n → Γ, (List.ofFn fun i => r (g i) - algebraMap R E (ψ i (g i))).prod = 0) → ∀ z : Fin n → MonoidAlgebra R Γ, (List.ofFn fun i => MonoidAlgebra.lift R E Γ r (z i) - algebraMap R E (MonoidAlgebra.lift R R Γ (ψ i) (z i))).prod = 0 := by sorry
