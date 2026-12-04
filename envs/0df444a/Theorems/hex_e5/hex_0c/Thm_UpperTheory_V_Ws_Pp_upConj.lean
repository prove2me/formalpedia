-- Prove2me | Theorems.hex_e5.hex_0c.Thm_UpperTheory_V_Ws_Pp_upConj
-- name    : UpperTheory.V.Ws.Pp.upConj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:35:45.306456+00:00
-- url     : https://prove2.me/theorems/e50c4b64-6e8d-52a7-aae8-28c2855f7100
-- title:
--   Pp: up Conj
-- statement:
--   The Pp construction uses the up Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L37-L46

import Definitions.hex_79.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_OfMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pp
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Ws.Pp.upConj {a b X : M4 R} (hab : a * b = 1) (ha : IsUp a) (hb : IsUp b) (hX : IsUp X) :
    IsUp (a * X * b) ∧ ∀ i, (a * X * b) i i = X i i := by sorry
