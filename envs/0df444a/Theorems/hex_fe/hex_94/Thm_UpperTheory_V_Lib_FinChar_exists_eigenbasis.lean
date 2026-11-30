-- Prove2me | Theorems.hex_fe.hex_94.Thm_UpperTheory_V_Lib_FinChar_exists_eigenbasis
-- name    : UpperTheory.V.Lib.FinChar.exists_eigenbasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:25.196424+00:00
-- url     : https://prove2.me/theorems/fe9442e8-ddff-4a69-8310-6b9c80d1ef75
-- title:
--   Fin Char: exists eigenbasis
-- statement:
--   The Fin Char construction uses the exists eigenbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FinChar.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FinChar.lean#L9-L25

import Mathlib
import Definitions.hex_ba.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FinChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.FinChar
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

theorem UpperTheory.V.Lib.FinChar.exists_eigenbasis (f : Module.End k (Fin n → k)) {m : ℕ} (hm : 0 < m) (hfm : f ^ m = 1) :
    ∃ (b : Module.Basis (Fin n) k (Fin n → k)) (d : Fin n → k), ∀ i, f (b i) = d i • b i := by sorry
