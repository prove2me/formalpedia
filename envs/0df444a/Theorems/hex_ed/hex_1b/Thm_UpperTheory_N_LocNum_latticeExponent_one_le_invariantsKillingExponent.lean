-- Prove2me | Theorems.hex_ed.hex_1b.Thm_UpperTheory_N_LocNum_latticeExponent_one_le_invariantsKillingExponent
-- name    : UpperTheory.N.LocNum.latticeExponent_one_le_invariantsKillingExponent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:40.400981+00:00
-- url     : https://prove2.me/theorems/ed1bf4d5-edb3-55b0-9f8b-ea58305a8a1b
-- title:
--   Loc Num: lattice Exponent one le invariants Killing Exponent
-- statement:
--   The Loc Num construction uses the lattice Exponent one le invariants Killing Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocNum.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocNum.lean#L71-L78

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.LocNum

theorem UpperTheory.N.LocNum.latticeExponent_one_le_invariantsKillingExponent (l N h n vd : ℕ) (hl : l.Prime) (U : Finset ℤ) (U' : Set ℤ) (hU : U' ⊆ U) (hn : U.card ≤ n)
    (hb : ∀ u ∈ U, -(h : ℤ) ≤ u ∧ u ≤ h) (hvd : vd ≤ LocalSituation.mN l (sN l N) (h + h)) :
    LocalSituation.cLL l (LocalSituation.mN l (sN l N) (h + h)) vd U' 0 1 ≤ c0L l N h n := by sorry
