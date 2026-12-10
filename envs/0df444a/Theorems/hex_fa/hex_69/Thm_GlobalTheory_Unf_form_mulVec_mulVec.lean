-- Prove2me | Theorems.hex_fa.hex_69.Thm_GlobalTheory_Unf_form_mulVec_mulVec
-- name    : GlobalTheory.Unf.form_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:36:36.919955+00:00
-- url     : https://prove2.me/theorems/fa695e01-90ad-5e90-97f4-5bed5921bae4
-- title:
--   Unf: form mul Vec mul Vec
-- statement:
--   The Unf construction uses the form mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionTrivialAfterFlagUnipotentFixing.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionTrivialAfterFlagUnipotentFixing.lean#L21-L28

import Mathlib
import Definitions.hex_e8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionLemmaOfWittCoreDescentStatement
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionTrivialAfterFlagUnipotentFixing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}

theorem GlobalTheory.Unf.form_mulVec_mulVec (S : HSp D) {k l : ℕ} (M : Mx D S.rank k) (N : Mx D S.rank l) (x : Fin k → AE D)
    (y : Fin l → AE D) :
    form S (M *ᵥ x) (N *ᵥ y) = (fun i => cA D (y i)) ⬝ᵥ ((adj N ⬝ (gA S ⬝ M)) *ᵥ x) := by sorry
