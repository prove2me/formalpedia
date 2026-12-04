-- Prove2me | Theorems.hex_f9.hex_4c.Thm_GlobalTheory_LineRealAd_finPart_smul
-- name    : GlobalTheory.LineRealAd.finPart_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:34:43.929658+00:00
-- url     : https://prove2.me/theorems/f94c2c6f-e74e-5016-b34b-816ecd9c56ae
-- title:
--   Line Real Ad: fin Part smul
-- statement:
--   The Line Real Ad construction uses the fin Part smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanLineEqRealScalarSmulSupported.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanLineEqRealScalarSmulSupported.lean#L36-L39

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_11.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanLineEqRealScalarSmulSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.LineRealAd
variable {D : D7}

theorem GlobalTheory.LineRealAd.finPart_smul (a : AF D.host.F) (x : AE D) :
    finPart D (a • x) = (a.2 ⊗ₜ[D.host.F] (1 : D.host.E)) * finPart D x := by sorry
