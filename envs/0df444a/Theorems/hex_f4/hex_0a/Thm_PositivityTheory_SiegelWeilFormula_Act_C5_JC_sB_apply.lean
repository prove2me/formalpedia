-- Prove2me | Theorems.hex_f4.hex_0a.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_sB_apply
-- name    : PositivityTheory.SiegelWeilFormula.Act.C5.JC.sB_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:53.179845+00:00
-- url     : https://prove2.me/theorems/f40aa0b4-dc7b-5cf8-9728-bf56d72cf35f
-- title:
--   JC: s B apply
-- statement:
--   The JC construction uses the s B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/HomExtensionByZeroOrthDecompRational.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/HomExtensionByZeroOrthDecompRational.lean#L161-L167

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_ef.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_HomExtensionByZeroOrthDecompRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.JC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {L : LD d}

theorem PositivityTheory.SiegelWeilFormula.Act.C5.JC.sB_apply (R : RD d) (b : Fin L.n → AE F E) (i l : Fin d.n) :
    sB R L b i l = (if i = L.i₀ then ext0 L b l else 0) +
      if l = L.i₀ then -(((R.ε : ℤ) : AE F E) * cA σ (ext0 L b i)) else 0 := by sorry
