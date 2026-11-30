-- Prove2me | Theorems.hex_e9.hex_de.Thm_GlobalTheory_T_exists_intPoly_esymm_eq_powerSum_multiset
-- name    : GlobalTheory.T.exists_intPoly_esymm_eq_powerSum_multiset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:28.689348+00:00
-- url     : https://prove2.me/theorems/e9debd7d-e507-4054-91f9-523087b6535f
-- title:
--   T: exists int Poly esymm eq power Sum multiset
-- statement:
--   The T construction uses the exists int Poly esymm eq power Sum multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntPolyEsymmEqPowerSumMultisetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntPolyEsymmEqPowerSumMultisetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultiset
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ba.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultisetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong

theorem GlobalTheory.T.exists_intPoly_esymm_eq_powerSum_multiset : ∀ a n : ℕ, 1 ≤ n → ∃ P : MvPolynomial (Fin (a + 1)) ℤ, ∀ s : Multiset ℂ, Multiset.card s = a → MvPolynomial.aeval (fun j : Fin (a + 1) => s.esymm j) P = (s.map (· ^ n)).sum := by sorry
