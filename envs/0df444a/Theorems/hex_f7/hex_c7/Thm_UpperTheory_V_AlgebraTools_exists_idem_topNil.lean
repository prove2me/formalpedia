-- Prove2me | Theorems.hex_f7.hex_c7.Thm_UpperTheory_V_AlgebraTools_exists_idem_topNil
-- name    : UpperTheory.V.AlgebraTools.exists_idem_topNil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:29:32.336263+00:00
-- url     : https://prove2.me/theorems/f7c7178b-20f2-40eb-a280-4be415cba278
-- title:
--   Algebra Tools: exists idem top Nil
-- statement:
--   The Algebra Tools construction uses the exists idem top Nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TnIdem.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TnIdem.lean#L8-L35

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_c2.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TnAlgMapSmulMem
import Definitions.hex_e2.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TnIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.exists_idem_topNil :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (κ : Type) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (T : κ → Module.End R M), (∀ i j, Commute (T i) (T j)) →
      ∃ e ∈ Algebra.adjoin R (Set.range T), IsIdempotentElem e ∧ LinearMap.range e = topNil (IsLocalRing.maximalIdeal R) T := by sorry
