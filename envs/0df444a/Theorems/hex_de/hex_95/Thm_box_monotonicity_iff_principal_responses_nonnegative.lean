-- Prove2me | Theorems.hex_de.hex_95.Thm_box_monotonicity_iff_principal_responses_nonnegative
-- name    : box_monotonicity_iff_principal_responses_nonnegative
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:42:55.392066+00:00
-- url     : https://prove2.me/theorems/de955593-7f81-5176-ae48-e707c8f84d43
-- title:
--   Monotone quadratic box optima characterized by principal responses
-- statement:
--   For a symmetric positive definite real quadratic form and fixed positive weights, constrained minimizers are coordinatewise nondecreasing in the weighted total for every box and every linear term exactly when every principal block maps its restricted weight vector to a nonnegative response under inversion.
-- source:
--   Formalized research result, inventory entry S03-02.

import Definitions.hex_f3.hex_24.Def_B66S0302
open scoped BigOperators
open QuadraticBox

theorem box_monotonicity_iff_principal_responses_nonnegative {ι : Type} [Fintype ι] [DecidableEq ι] (H : Mat ι) (w : Vec ι) (pd : Positive H) (wp : ∀ i,0<w i) : monotoneBoxes H w ↔ nonnegativeBlocks H w := by sorry
