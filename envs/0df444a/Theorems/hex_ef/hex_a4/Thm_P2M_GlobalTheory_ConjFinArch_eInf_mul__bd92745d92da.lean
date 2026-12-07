-- Prove2me | Theorems.hex_ef.hex_a4.Thm_P2M_GlobalTheory_ConjFinArch_eInf_mul__bd92745d92da
-- name    : P2M_GlobalTheory_ConjFinArch_eInf_mul__bd92745d92da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:05.643476+00:00
-- url     : https://prove2.me/theorems/efa460cf-1fe3-586b-a73f-c8285adad6e1
-- title:
--   P2 M Global Theory Conj Fin Arch e Inf mul  bd92745d92da: P2 M Global Theory Conj Fin Arch e Inf mul  bd92745d92da
-- statement:
--   The P2 M Global Theory Conj Fin Arch e Inf mul  bd92745d92da construction uses the P2 M Global Theory Conj Fin Arch e Inf mul  bd92745d92da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchSupportedSmulConjugateUnitarySubOneEqZero.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchSupportedSmulConjugateUnitarySubOneEqZero.lean#L44-L46

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartzStatement
import Definitions.hex_89.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchSupportedSmulConjugateUnitarySubOneEqZero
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
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ConjFinArch
variable {D : D7}

theorem P2M_GlobalTheory_ConjFinArch_eInf_mul__bd92745d92da (a : AF D.host.F) : eInf D.host.F * a = incInf D.host.F (fstA D.host.F a) := by sorry

alias «GlobalTheory».«ConjFinArch».«eInf_mul'» := P2M_GlobalTheory_ConjFinArch_eInf_mul__bd92745d92da
