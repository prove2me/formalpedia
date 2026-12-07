-- Prove2me | Theorems.hex_f4.hex_fc.Thm_P2M_Formalism_MainNotions_Gaps_CC_rankM_of_cls__f84b34f1d83f
-- name    : P2M_Formalism_MainNotions_Gaps_CC_rankM_of_cls__f84b34f1d83f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:46:58.645176+00:00
-- url     : https://prove2.me/theorems/f4fc4ff1-f594-5ce4-9ac6-e98933281b54
-- title:
--   P2 M Formalism Main Notions Gaps CC rank M of cls  f84b34f1d83f: P2 M Formalism Main Notions Gaps CC rank M of cls  f84b34f1d83f
-- statement:
--   The P2 M Formalism Main Notions Gaps CC rank M of cls  f84b34f1d83f construction uses the P2 M Formalism Main Notions Gaps CC rank M of cls  f84b34f1d83f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountRec.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountRec.lean#L69-L71

import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {D : D7}

theorem P2M_Formalism_MainNotions_Gaps_CC_rankM_of_cls__f84b34f1d83f (X : ClsTie D)
    (hr : ∀ u, D.duS u = Fintype.card ((D.mem u).C.cls 0) * FR.fibreDim (D.hcW u)) : LinkB.RankM D := by sorry

alias «Formalism».«MainNotions».«Gaps».«CC».«rankM_of_cls'» := P2M_Formalism_MainNotions_Gaps_CC_rankM_of_cls__f84b34f1d83f
