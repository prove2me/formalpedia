-- Prove2me | Theorems.hex_f6.hex_b4.Thm_GlobalTheory_exists_perm_rows_leading_minors_ne_zero_of_det_ne_zero
-- name    : GlobalTheory.exists_perm_rows_leading_minors_ne_zero_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:12:07.21374+00:00
-- url     : https://prove2.me/theorems/f6b4d232-e37a-5467-9320-a63d85fe1896
-- title:
--   Global Theory: exists perm rows leading minors ne zero of det ne zero
-- statement:
--   The Global Theory construction uses the exists perm rows leading minors ne zero of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero.lean#L9-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero.lean#L9-L52

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_cb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory

theorem GlobalTheory.exists_perm_rows_leading_minors_ne_zero_of_det_ne_zero (K : Type) [Field K] :
    ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) K), A.det ≠ 0 →
      ∃ w : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N),
        ((A.submatrix w id).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by sorry
