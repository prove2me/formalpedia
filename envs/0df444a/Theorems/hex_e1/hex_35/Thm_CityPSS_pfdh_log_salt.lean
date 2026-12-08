-- Prove2me | Theorems.hex_e1.hex_35.Thm_CityPSS_pfdh_log_salt
-- name    : CityPSS.pfdh_log_salt
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.859576+00:00
-- url     : https://prove2.me/theorems/e135a6ad-5494-5078-8409-ebce5a80d2f2
-- title:
--   A salt of about $\log_2 q_S$ bits gives a tight PFDH reduction
-- statement:
--   In the PFDH setting of `pfdh_tight`, if the salt space has $|R_s|\ge 2q_S$ elements, then every forger $A$ with at most $q_S$ signing queries satisfies
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{PFDH}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}_f(\mathrm{pfdhRed}(q_S,q_S,1,A)),$$
--   where $\mathrm{pfdhRed}(q_S,q_S,1,A)$ puts every message of embedding type and makes its first $q_S$ pre-drawn salts signable.
-- source:
--   J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062 (PFDH with $k_0\approx\log_2 q_S$ salt bits is tightly secure); constant 2 is ours

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **A salt of about `log₂ qS` bits gives a tight reduction (Cor02).** If the salt space
has at least `2 qS` elements, the EUF-CMA advantage of every PFDH forger with at most
`qS` signing queries is at most twice the one-wayness advantage of
`pfdhRed f qS qS 1 A` (every message of embedding type, lists of length `qS`). -/
theorem pfdh_log_salt {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (hRs : 2 * qS ≤ Fintype.card Rs)
    (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    advPFDH f qS A ≤ 2 * advOW f (pfdhRed f qS qS 1 A) := by
  sorry

end CityPSS
