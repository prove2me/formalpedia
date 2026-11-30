-- Prove2me | Theorems.hex_f7.hex_e7.Thm_ActuarialValuation_trancheSchemePension_zero
-- name    : ActuarialValuation.trancheSchemePension_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T19:22:52.67408+00:00
-- url     : https://prove2.me/theorems/f7e73814-8b49-4a10-b8e7-a5a35cd2f898
-- title:
--   trancheSchemePension zero
-- statement:
--   Original derived theorem for UK DB pension valuation. No tranches means no payable scheme pension. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   P_{\rm total}(0)=0
--   $$
-- source:
--   Original derived result. Separate factor by pension tranche; multi-tranche actuarial equivalence, section 18 eq. (58)-(60). UK DB Retirement Factors Mathematical Framework, controlled version 5.3.0 (13 July 2026), Chapter 18, tranche equations (58)-(60); Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/contents/9EAA5D04EA64E67BC84F7555AC82B4D1. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: UK_DB_Retirement_Factors_Mathematical_Framework_v5_3_0.pdf, Chapter 18, printed page 102, Eq. 58-60.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_bd.hex_ec.Def_actuarial_trancheSchemePension

namespace ActuarialValuation

theorem trancheSchemePension_zero (P A D : ℕ → ℝ) :
  trancheSchemePension P A D 0 = 0 := by sorry

end ActuarialValuation
