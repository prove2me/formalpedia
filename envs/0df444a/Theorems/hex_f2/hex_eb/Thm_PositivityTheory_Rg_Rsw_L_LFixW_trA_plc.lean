-- Prove2me | Theorems.hex_f2.hex_eb.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trA_plc
-- name    : PositivityTheory.Rg.Rsw.L.LFixW.trA_plc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:50:15.175581+00:00
-- url     : https://prove2.me/theorems/f2eb4072-1682-5a45-a4d0-8ffdfc8b3e57
-- title:
--   LFix W: tr A plc
-- statement:
--   The LFix W construction uses the tr A plc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixW_C.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixW_C.lean#L153-L162

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.StdUnn
variable {D : D7}

theorem PositivityTheory.Rg.Rsw.L.LFixW.trA_plc (v : Pl D) (t : Fv D.host.F v ⊗[D.host.F] D.host.E) :
    trA (plc D.host.E v t) =
      pairA D.host.F 0 (singleV D.host.F v (Algebra.trace (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) t)) := by sorry
