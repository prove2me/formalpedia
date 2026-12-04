-- Prove2me | Theorems.hex_dd.hex_45.Thm_P2M_PositivityTheory_ThK_SplitAsm_oneMaps_p__5d4a8cba3ba0
-- name    : P2M_PositivityTheory_ThK_SplitAsm_oneMaps_p__5d4a8cba3ba0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:12.843462+00:00
-- url     : https://prove2.me/theorems/dd45bae3-bb97-57d2-b049-b44568ae3b6f
-- title:
--   P2 M Positivity Theory Th K Split Asm one Maps p  5d4a8cba3ba0: P2 M Positivity Theory Th K Split Asm one Maps p  5d4a8cba3ba0
-- statement:
--   The P2 M Positivity Theory Th K Split Asm one Maps p  5d4a8cba3ba0 construction uses the P2 M Positivity Theory Th K Split Asm one Maps p  5d4a8cba3ba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L30-L31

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

theorem P2M_PositivityTheory_ThK_SplitAsm_oneMaps_p__5d4a8cba3ba0 (v : Pl F) (P : Type) [AddCommGroup P] [Module ℂ P] p p' :
    (oneMaps (a := a) (a' := a') v P p p').p' v = p' := by sorry

alias «PositivityTheory».«ThK».«SplitAsm».«oneMaps_p'» := P2M_PositivityTheory_ThK_SplitAsm_oneMaps_p__5d4a8cba3ba0
