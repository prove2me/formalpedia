-- Prove2me | Theorems.hex_9e.hex_12.Thm_A4ForkPinning_info_semiprime_split_count
-- name    : A4ForkPinning.info_semiprime_split_count
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:25:54.979058+00:00
-- url     : https://prove2.me/theorems/9e1239d7-8fb3-49e8-b4e8-bb6f415dbc26
-- title:
--   Split-count law.
-- statement:
--   **Split-count law.**  `I(N mod 9 ; #split factors) = H(4/9, 4/9, 1/9) - H(1/3)`:
--   the order-`3` split-count law of the abelian theory holds verbatim on the
--   non-abelian `A₄`-field — only the character matters.
--
--   ```lean
--   theorem A4ForkPinning.info_semiprime_split_count:
--       infoGen w3 splitDist = entropy (![4 / 9, 4 / 9, 1 / 9] : Fin 3 → ℝ) - hb (1 / 3) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/A4ForkPinning/Semiprime.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/A4ForkPinning/Semiprime.lean#L187

-- Thm stub generated from Algebra/A4ForkPinning/Semiprime.lean
import Mathlib
import Definitions.hex_d8.hex_d6.Def_Algebra_A4ForkPinning_Information
import Definitions.hex_ca.hex_78.Def_Algebra_A4ForkPinning_Resolvent
import Definitions.hex_82.hex_11.Def_Algebra_A4ForkPinning_Semiprime
/-
# The order-3 channel on a non-abelian field: semiprime level

`N = p·q` with `p, q` unramified.  The dial is again the residue `N mod 9`; since
the cubic character is multiplicative (`chi9_mul`), the dial sees only the *sum*
`s = chi9(p) + chi9(q) ∈ ℤ/3` of the two cube classes, which are independent and
uniform (Chebotarev for the `A₄`-field, Dirichlet for the classes).

All the observables of the experiment are computed here **exactly**:

* `A4ForkPinning.info_semiprime_and` — `I(N mod 9 ; both split) = H(1/9) - (1/3)H(1/3)`
  (`= 0.1972…`, measured `0.1997`) — again an instance of the leakage law;
* `A4ForkPinning.info_semiprime_or`  — `I(N mod 9 ; some split) = H(5/9) - H(1/3)`
  (`= 0.0728…`, measured `0.0688`);
* `A4ForkPinning.info_semiprime_xor` — `I(N mod 9 ; exactly one) = H(4/9) - (2/3)H(1/3)`
  (`= 0.3789…`, measured `0.3736`);
* `A4ForkPinning.info_semiprime_split_count` — `I(N mod 9 ; #split) = H(4/9,4/9,1/9) - H(1/3)`
  (`= 0.4739…`, measured `0.4710`), the paper-74 order-3 split-count law, here on a
  **non-abelian** field;
* `A4ForkPinning.info_semiprime_which_factor` — **the which-factor wall**: the dial
  carries *exactly zero* bits about which of the two factors split.

Every conditional rate used below is justified by an exact count of pairs
(`and_rate_eq_count` etc.), not postulated.
-/

open A4ForkPinning

open Finset

/-! ## The dial of a semiprime -/


/-! ## Counting pairs of cube classes -/














/-! ## Conditional rates -/












/-! ## Exact information laws -/






/-! ## The split-count channel -/

theorem A4ForkPinning.info_semiprime_split_count:
    infoGen w3 splitDist = entropy (![4 / 9, 4 / 9, 1 / 9] : Fin 3 → ℝ) - hb (1 / 3) := by sorry
