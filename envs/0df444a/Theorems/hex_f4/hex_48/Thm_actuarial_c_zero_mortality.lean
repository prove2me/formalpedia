-- Prove2me | Theorems.hex_f4.hex_48.Thm_actuarial_c_zero_mortality
-- name    : actuarial_c_zero_mortality
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T21:23:22.088439+00:00
-- url     : https://prove2.me/theorems/f448bf34-ef10-4262-a20b-bbc80bb4e6c6
-- title:
--   Without covered deaths insurance EPV vanishes
-- statement:
--   Without covered deaths insurance EPV vanishes.
--
--   Mathematical relation:
--
--   $$
--   p_j=0\ (j<h)\Longrightarrow A(b)=0
--   $$
--
--   For this statement, the yearly death event, valuation origin and life-law normalisation follow the stated hypotheses. Death benefits are settled at the end of the policy year, whereas a maturity amount is payable at its anniversary. Every formula represents a currently open formal obligation unless it is a definition.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Section 5.2, variable death-benefit vector, printed p. 62. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_01.hex_6d.Def_actuarial_c_death
import Definitions.hex_d4.hex_aa.Def_actuarial_c_path
import Definitions.hex_35.hex_94.Def_actuarial_c_epv

open ActuarialAssurances

theorem actuarial_c_zero_mortality (h : ℕ) (v : ℝ) (b p : ℕ → ℝ) (hz : ∀ j, j < h → p j = 0) : epv h v b p=0 := by sorry
