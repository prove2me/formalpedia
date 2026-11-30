-- Prove2me | Theorems.hex_e1.hex_03.Thm_N4Code_class1_psi_nonneg_c3one
-- name    : N4Code.class1_psi_nonneg_c3one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:52.811516+00:00
-- url     : https://prove2.me/theorems/e103fe37-ca57-49db-8047-6d6c66967090
-- title:
--   N4 Code: class1 psi nonneg c3one
-- statement:
--   With |3| = 1, Ψ_d ≥ 0 for all d (thm:301 Class-I-b): below n/2−1 the
--   α⁵ sum vanishes (eq. 5yc1), at d = n/2 the eq. of5 comparison applies, and
--   above it the eq. of5 + eq. of6 comparisons apply.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6592-L6748
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6592-L6748

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_nonneg_c3one {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (hodd5 : Odd (count C 5)) :
    Psi C t d ≥ 0 := by sorry
