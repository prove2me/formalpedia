-- Prove2me | Theorems.hex_f9.hex_a3.Thm_UpperTheory_natCast_prime_ne_zero_and_not_isUnit_integers
-- name    : UpperTheory.natCast_prime_ne_zero_and_not_isUnit_integers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:42:33.464274+00:00
-- url     : https://prove2.me/theorems/f9a37a18-17b8-511d-9b22-79bcb67fa85b
-- title:
--   Upper Theory: nat Cast prime ne zero and not is Unit integers
-- statement:
--   The Upper Theory construction uses the nat Cast prime ne zero and not is Unit integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/NatCastPrimeNeZeroAndNotIsUnitIntegers.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/NatCastPrimeNeZeroAndNotIsUnitIntegers.lean#L14-L44

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_cd.hex_26.Def_Development_AutomorphicArithmetic_EtaleIdempotents_NatCastPrimeNeZeroAndNotIsUnitIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison

theorem UpperTheory.natCast_prime_ne_zero_and_not_isUnit_integers :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}, (l : OK l K) ≠ 0 ∧ ¬ IsUnit (l : OK l K) := by sorry
