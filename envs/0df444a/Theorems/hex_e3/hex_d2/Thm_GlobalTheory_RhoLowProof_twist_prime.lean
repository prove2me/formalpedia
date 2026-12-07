-- Prove2me | Theorems.hex_e3.hex_d2.Thm_GlobalTheory_RhoLowProof_twist_prime
-- name    : GlobalTheory.RhoLowProof.twist_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:45.443705+00:00
-- url     : https://prove2.me/theorems/e3d27c51-f37d-50fa-b859-5962c7da1387
-- title:
--   Rho Low Proof: twist prime
-- statement:
--   The Rho Low Proof construction uses the twist prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LValueRatioLowerBoundGauge.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LValueRatioLowerBoundGauge.lean#L56-L59

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationGeOfIntegralAtPrimeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaValuesAtNegIntUniqueStatement
import Definitions.hex_58.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleIsCMValueHeckeCharacterStatement
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderSplitCoprimeConductorStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleRamifiedAtTwistPlaceStatement
import Definitions.hex_7d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderPrimeNotMemOfNormCoprimeStatement
import Definitions.hex_91.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LValueRatioLowerBoundGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
open Formalism.DivisionValues (vw)
open GlobalTheory GlobalTheory.RhoLowProof
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
open Classical

theorem GlobalTheory.RhoLowProof.twist_prime (t : T) {l : ℕ} (hl : l.Prime) {w : Formalism.PairingDivisionLocalBalance.Pl D.what₂.LL} (hlw : (l : 𝓞 D.what₂.LL) ∈ w.asIdeal)
    (hQ : (GlobalTheory.SqTop.Qn G t : 𝓞 D.what₂.LL) ∉ w.asIdeal) :
    ∀ q ∈ (GlobalTheory.SqTop.twPl G t).image (fun P => P.under (𝓞 D.host.F)), (l : 𝓞 D.host.F) ∉ q.asIdeal := by sorry
