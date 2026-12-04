-- Prove2me | Theorems.hex_e5.hex_df.Thm_PositivityTheory_ThK_SplitAsm_finSplit_of
-- name    : PositivityTheory.ThK.SplitAsm.finSplit_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:08.591179+00:00
-- url     : https://prove2.me/theorems/e5df2189-7dad-55f7-93b9-480801e39ebf
-- title:
--   Split Asm: fin Split of
-- statement:
--   The Split Asm construction uses the fin Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L169-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L169-L232

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
attribute [local instance] PositivityTheory.ThK.SplitAsm.measFv
attribute [local instance] PositivityTheory.ThK.SplitAsm.borelFv

theorem PositivityTheory.ThK.SplitAsm.finSplit_of (hU : UnrMaps) (hI : IndIrred) (hIw : IndIwasawa) (hD : Dict) (hAU : ActsUniq) (hC : ChrFacts)
    (hZ : IntEq) : FinSplit := by sorry
