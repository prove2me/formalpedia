-- Prove2me | Theorems.hex_fa.hex_6d.Thm_SumsDifferences_GridClosedForm_inv_all
-- name    : SumsDifferences.GridClosedForm.inv_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:04.579063+00:00
-- url     : https://prove2.me/theorems/fa6d1b5d-72de-435b-8734-1bc8355ba63f
-- title:
--   Grid Closed Form: inv all
-- statement:
--   **The invariant** (Lemma 5.4, inequality (5.2)).
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L318-L323
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L318-L323

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
include hsym hcx hlk hs hstar

theorem SumsDifferences.GridClosedForm.inv_all (m : ℕ) :
    (Nin - Z (m + 2)) * L ≤ Lam * S + (Z (m + 1) - Z (m + 2)) * h 0 (m + 3)
      - Z (m + 1) * h (m + 2) (m + 3) := by sorry
