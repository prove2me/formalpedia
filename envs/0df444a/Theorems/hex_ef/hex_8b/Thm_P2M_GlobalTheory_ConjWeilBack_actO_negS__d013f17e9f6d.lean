-- Prove2me | Theorems.hex_ef.hex_8b.Thm_P2M_GlobalTheory_ConjWeilBack_actO_negS__d013f17e9f6d
-- name    : P2M_GlobalTheory_ConjWeilBack_actO_negS__d013f17e9f6d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:45:43.355091+00:00
-- url     : https://prove2.me/theorems/ef8bdd5c-49e5-51f0-ae5c-bd3c1c3a77ab
-- title:
--   P2 M Global Theory Conj Weil Back act O neg S  d013f17e9f6d: P2 M Global Theory Conj Weil Back act O neg S  d013f17e9f6d
-- statement:
--   The P2 M Global Theory Conj Weil Back act O neg S  d013f17e9f6d construction uses the P2 M Global Theory Conj Weil Back act O neg S  d013f17e9f6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumComplexConjugateOfNegHermitianSpace.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumComplexConjugateOfNegHermitianSpace.lean#L23-L25

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpace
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
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.ConjWeilBack
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ChiGrid
variable {D : D7}

theorem P2M_GlobalTheory_ConjWeilBack_actO_negS__d013f17e9f6d (S T : HSp D) (g : GA D (negSp S)) (h : GA D T) (w : WO S T) :
    actO (negSp S) T g h w = actO S T (ofSgn true S g) h w := by sorry

alias «GlobalTheory».«ConjWeilBack».«actO_negS'» := P2M_GlobalTheory_ConjWeilBack_actO_negS__d013f17e9f6d
