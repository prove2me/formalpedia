-- Prove2me | Theorems.hex_fd.hex_e0.Thm_P2M_GlobalTheory_ColPeriod_TopTwist_psi_add_int__4efad6c5b185
-- name    : P2M_GlobalTheory_ColPeriod_TopTwist_psi_add_int__4efad6c5b185
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:15.701489+00:00
-- url     : https://prove2.me/theorems/fde03e48-acb9-5a34-80b1-242756552e03
-- title:
--   P2 M Global Theory Col Period Top Twist psi add int  4efad6c5b185: P2 M Global Theory Col Period Top Twist psi add int  4efad6c5b185
-- statement:
--   The P2 M Global Theory Col Period Top Twist psi add int  4efad6c5b185 construction uses the P2 M Global Theory Col Period Top Twist psi add int  4efad6c5b185 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfPow.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfPow.lean#L63-L65

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator GlobalTheory.LastSteps
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.TopTwist
variable {X : Fields} {SB : Finset (HeightOneSpectrum (𝓞 X.E))} {c : LocCst X SB}

theorem P2M_GlobalTheory_ColPeriod_TopTwist_psi_add_int__4efad6c5b185 (hc : c.Ok) (P : SB) {a b : X.E} (ha : IntAt P.1 ((qOf P.1 : X.E) ^ c.D P * a)) (hb : IntAt P.1 b) :
    c.psi P (a + b) = c.psi P a := by sorry

alias «GlobalTheory».«ColPeriod».«TopTwist».«psi_add_int'» := P2M_GlobalTheory_ColPeriod_TopTwist_psi_add_int__4efad6c5b185
