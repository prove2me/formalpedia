-- Prove2me | Theorems.hex_f6.hex_91.Thm_UpperTheory_V_Ws_Lab_upConj
-- name    : UpperTheory.V.Ws.Lab.upConj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:27.877472+00:00
-- url     : https://prove2.me/theorems/f69159e0-0d77-56ae-ab93-47cd3c992d69
-- title:
--   Lab: up Conj
-- statement:
--   The Lab construction uses the up Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/UpConj.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/UpConj.lean#L27-L37

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_57.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_UpConj
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Lab.upConj :
    ∀ (R : Type) [CommRing R] (b T : M4 R), IsGSp 1 b → IsUp b → IsUp T → IsUp (b * T * adj b) ∧ ∀ i, (b * T * adj b : M4 R) i i = T i i := by sorry
