-- Prove2me | Theorems.hex_f3.hex_6e.Thm_GlobalTheory_DenSumPf_maxConductorExponent_grid_eq_zero_of_good_prime
-- name    : GlobalTheory.DenSumPf.maxConductorExponent_grid_eq_zero_of_good_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:34.622695+00:00
-- url     : https://prove2.me/theorems/f36ed40a-52a5-5be9-afee-cbfb10332133
-- title:
--   Den Sum Pf: max Conductor Exponent grid eq zero of good prime
-- statement:
--   The Den Sum Pf construction uses the max Conductor Exponent grid eq zero of good prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L108-L122

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
variable {D : D7} {T : Type} {Lc : LevCh D T}

theorem GlobalTheory.DenSumPf.maxConductorExponent_grid_eq_zero_of_good_prime (P : Places Lc) {l : ℕ} (hl : l.Prime) (h1 : l ≠ D.host.g 0) (h2 : l ≠ D.host.g 1)
    (h3 : l ≠ D.host.pde) (h4 : l ≠ D.host.pde') (h5 : l ≠ q0 D) : a0 (condF P) l = 0 := by sorry
