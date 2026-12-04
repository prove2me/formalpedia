-- Prove2me | Theorems.hex_ea.hex_d2.Thm_GlobalTheory_HoweD_QuadFockD_eS_ne
-- name    : GlobalTheory.HoweD.QuadFockD.eS_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:20.263705+00:00
-- url     : https://prove2.me/theorems/ead297fd-e8a5-5f9d-bb62-6d3565607494
-- title:
--   Quad Fock D: e S ne
-- statement:
--   The Quad Fock D construction uses the e S ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionQuadraticOperatorsFactorSignatures.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionQuadraticOperatorsFactorSignatures.lean#L36-L38

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
import Definitions.hex_5b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticQuadraticOperatorEqSumSymplecticDualStatement
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadraticStatement
import Definitions.hex_73.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionQuadraticOperatorsFactorSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.QuadFockD
open GlobalTheory.RealLift.QuadFock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}

theorem GlobalTheory.HoweD.QuadFockD.eS_ne (w : ι) (a : Ix (P w) (Q w)) (b : Ix (R w) (S w)) (x : ℂ) {w' : ι} (h : w' ≠ w) :
    eS w a b x w' = 0 := by sorry
