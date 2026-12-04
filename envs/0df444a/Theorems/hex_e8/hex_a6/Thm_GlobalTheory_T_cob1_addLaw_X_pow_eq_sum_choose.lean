-- Prove2me | Theorems.hex_e8.hex_a6.Thm_GlobalTheory_T_cob1_addLaw_X_pow_eq_sum_choose
-- name    : GlobalTheory.T.cob1_addLaw_X_pow_eq_sum_choose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:12.875497+00:00
-- url     : https://prove2.me/theorems/e8a63f50-1a91-588c-8397-bf80dd5af779
-- title:
--   T: cob1 add Law X pow eq sum choose
-- statement:
--   The T construction uses the cob1 add Law X pow eq sum choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryOneAdditiveFormalGroupLawXPowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryOneAdditiveFormalGroupLawXPowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneAdditiveFormalGroupLawXPow
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_0e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneAdditiveFormalGroupLawXPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cob1_addLaw_X_pow_eq_sum_choose : ∀ (R : Type) [CommRing R] (d N : ℕ) (m : Fin d), 1 ≤ N → cob1 (addLaw R d) (X m ^ N) = ∑ i ∈ Finset.Ioo 0 N, monomial (Finsupp.single (Sum.inl m) i + Finsupp.single (Sum.inr m) (N - i)) (N.choose i : R) := by sorry
