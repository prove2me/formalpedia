-- Prove2me | Theorems.hex_de.hex_80.Thm_PermanentRollout_sourceBlockGluedFibre_eq
-- name    : PermanentRollout.sourceBlockGluedFibre_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/de80df5c-bcca-424f-90ae-ee6b5e6afa51
-- title:
--   PermanentRollout.sourceBlockGluedFibre_eq
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem PermanentRollout.sourceBlockGluedFibre_eq
    {R : Type*} [CommSemiring R] (r s d : ℕ)
    (X : Matrix (Fin r) (Fin s) R)
    (U : Matrix (Fin r) (Fin (r - d)) R)
    (I : Finset (Fin r)) (J : Finset (Fin s))
    (hJ : J.card = d) :
    sourceBlockGluedFibre r s d X U I J =
      ((s - d).factorial : R) *
        (sourceBlockAlpha r d U I * sourceBlockMinor r s X I J) := by sorry
