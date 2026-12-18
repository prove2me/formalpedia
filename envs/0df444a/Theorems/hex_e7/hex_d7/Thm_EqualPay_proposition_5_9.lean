-- Prove2me | Theorems.hex_e7.hex_d7.Thm_EqualPay_proposition_5_9
-- name    : EqualPay.proposition_5_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:40.68881+00:00
-- url     : https://prove2.me/theorems/e7d76337-de65-5915-9bc3-9210d32561ce
-- title:
--   Proposition 5.9 (Lower Bound on Price of Equality for Subadditive f) — price of equality ≥ √n/16
-- statement:
--   For every $n\ge16$ some binary-action instance with $n$ agents and subadditive $f:2^A\to[0,1]$ (standing assumptions) has $OPT_{eq}>0$ and $OPT_{unc}\ge(\sqrt n/16)\,OPT_{eq}$.
--
--   Differences from the source:
--   - reading: there exists an instance with PoE Ω(√n) → for every n ≥ 16 an instance with n agents and OPT_unc ≥ (√n/16) OPT_eq; reason: the proof's explicit bound; it assumes n ≥ 16 'without loss of generality'
--   - reading: the price of equality OPT_unc/OPT_eq → multiplicative form with OPT_eq > 0; reason: avoids division; a zero equal-pay optimum would make the ratio undefined
--   - encoding: a binary-action instance (|T_i| = 1) → an instance with m = n and owner = id; reason: every binary-action instance is a relabelling of one whose i-th action belongs to agent i
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Proposition 5.9, p. 27

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

/-- **Proposition 5.9** (Lower Bound on Price of Equality for Subadditive `f`; arXiv:2601.15478v2, p. 27). There
exists an instance with subadditive `f` for which the price of equality is `Ω(√n)`.

**Formalization Note** The proof's explicit bound: for every `n ≥ 16` some binary-action instance (`owner = id`)
with subadditive `f : 2^A → [0, 1]` has a positive equal-pay optimum and `OPT_unc ≥ (√n/16) · OPT_eq`. -/
theorem proposition_5_9 (n : ℕ) (hn : 16 ≤ n) :
    ∃ I : Instance n n, I.owner = id ∧ I.IsValid ∧ IsSubadditive I.f ∧ 0 < I.OPTeq ∧
      Real.sqrt n / 16 * I.OPTeq ≤ I.OPTunc := by sorry

end EqualPay
