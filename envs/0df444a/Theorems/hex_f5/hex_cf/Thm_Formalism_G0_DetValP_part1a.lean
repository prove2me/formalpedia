-- Prove2me | Theorems.hex_f5.hex_cf.Thm_Formalism_G0_DetValP_part1a
-- name    : Formalism.G0.DetValP.part1a
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:09:00.211979+00:00
-- url     : https://prove2.me/theorems/f5cf0637-d25a-4c6b-8279-0f9cdbb07b5e
-- title:
--   Det Val P: part1a
-- statement:
--   The Det Val P construction uses the part1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetVal.lean#L60-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetVal.lean#L60-L84

import Definitions.hex_f5.hex_e3.Def_Formalism_SubspaceCounting_StatementW
import Definitions.hex_be.hex_5d.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_DetVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.DetValP
open Formalism.G0
variable {K ι : Type} [Field K] [DecidableEq ι]

theorem Formalism.G0.DetValP.part1a {L : Type} [Field L] [Algebra K L] {r : ℕ} (hr : 1 ≤ r) (vec : ι → Bool)
    (S : Finset ι) (A : Fin r → ι) (hv : ∀ l, vec (A l) = true) (hS : ∀ l, A l ∈ S)
    (g : GL (Fin r) L) :
    MvPolynomial.C Polynomial.X ∣ substS (K := K) vec S g (detLetters A) := by sorry
