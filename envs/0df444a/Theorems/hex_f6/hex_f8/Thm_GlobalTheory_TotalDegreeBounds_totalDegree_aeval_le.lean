-- Prove2me | Theorems.hex_f6.hex_f8.Thm_GlobalTheory_TotalDegreeBounds_totalDegree_aeval_le
-- name    : GlobalTheory.TotalDegreeBounds.totalDegree_aeval_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:59.786641+00:00
-- url     : https://prove2.me/theorems/f6f8920a-e34a-587b-909e-225ab711e8dc
-- title:
--   Total Degree Bounds: total Degree aeval le
-- statement:
--   The Total Degree Bounds construction uses the total Degree aeval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeSumXMulCLe.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeSumXMulCLe.lean#L8-L23

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeSumXMulCLe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TotalDegreeBounds
open MvPolynomial

theorem GlobalTheory.TotalDegreeBounds.totalDegree_aeval_le {σ τ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (f : σ → MvPolynomial τ A) (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by sorry
