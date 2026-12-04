-- Prove2me | Theorems.hex_e7.hex_8a.Thm_P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__val_555c15310672
-- name    : P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__val_555c15310672
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:07.695013+00:00
-- url     : https://prove2.me/theorems/e78a6998-29ae-5c12-998b-f4c3c63f3a04
-- title:
--   P2 M Global Theory Type Asm Cov Trans mk UJ  val 555c15310672: P2 M Global Theory Type Asm Cov Trans mk UJ  val 555c15310672
-- statement:
--   The P2 M Global Theory Type Asm Cov Trans mk UJ  val 555c15310672 construction uses the P2 M Global Theory Type Asm Cov Trans mk UJ  val 555c15310672 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L46-L48

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {n m : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__val_555c15310672 (M : Matrix (Fin n) (Fin n) ℂ) (h : Formalism.REAL.inUJ ε M) :
    Formalism.MainNotions.S.uMat (mkUJ' ε M) = M := by sorry

alias «GlobalTheory».«TypeAsm».«CovTrans».«mkUJ'_val» := P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__val_555c15310672
