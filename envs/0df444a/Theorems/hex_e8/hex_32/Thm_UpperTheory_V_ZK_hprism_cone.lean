-- Prove2me | Theorems.hex_e8.hex_32.Thm_UpperTheory_V_ZK_hprism_cone
-- name    : UpperTheory.V.ZK.hprism_cone
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:35.444405+00:00
-- url     : https://prove2.me/theorems/e83226c3-01c1-5b09-8b49-d3fdac19db26
-- title:
--   ZK: hprism cone
-- statement:
--   The ZK construction uses the hprism cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L85-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L85-L105

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}

theorem UpperTheory.V.ZK.hprism_cone (f : G → G) (a : G) (n : ℕ) (y : Ch A G n) :
    hprism A f (n + 1) (cone A a n y) =
      cone A a (n + 1) (cone A (f a) n (hmap A f n y)) - cone A a (n + 1) (hprism A f n y) := by sorry
