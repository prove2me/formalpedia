-- Prove2me | Theorems.hex_f5.hex_32.Thm_GlobalTheory_LawDer_MonoIter_prod_X_pow
-- name    : GlobalTheory.LawDer.MonoIter.prod_X_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:14.040172+00:00
-- url     : https://prove2.me/theorems/f5323937-22b4-5301-9665-70065fd78b63
-- title:
--   Mono Iter: prod X pow
-- statement:
--   The Mono Iter construction uses the prod X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L44-L61

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.LawDer.MonoIter.prod_X_pow (n : Fin d → ℕ) :
    (∏ j, (X j : MvPowerSeries (Fin d) R) ^ n j) =
      monomial (Finsupp.equivFunOnFinite.symm n) 1 := by sorry
