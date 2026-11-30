-- Prove2me | Theorems.hex_e3.hex_04.Thm_GlobalTheory_T_exists_prime_root_valuation_quotient
-- name    : GlobalTheory.T.exists_prime_root_valuation_quotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:01:52.770925+00:00
-- url     : https://prove2.me/theorems/e304e9e9-9cbb-5220-8445-a42ac40b749f
-- title:
--   T: exists prime root valuation quotient
-- statement:
--   The T construction uses the exists prime root valuation quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimeRootValuationQuotientStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimeRootValuationQuotientStatement.lean#L8-L9

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimeRootValuationQuotient
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_6b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimeRootValuationQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_root_valuation_quotient : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), A.IsTest → ∃ ϖ : A.U, ϖ ^ l = (l : A.U) ∧ R.Val0 (A.U ⧸ Ideal.span {ϖ ^ 2}) ∧ R.Aic (A.U ⧸ Ideal.span {ϖ ^ 2}) := by sorry
