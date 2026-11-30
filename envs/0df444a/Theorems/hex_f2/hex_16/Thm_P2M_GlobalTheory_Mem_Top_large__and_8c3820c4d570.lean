-- Prove2me | Theorems.hex_f2.hex_16.Thm_P2M_GlobalTheory_Mem_Top_large__and_8c3820c4d570
-- name    : P2M_GlobalTheory_Mem_Top_large__and_8c3820c4d570
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:06.94806+00:00
-- url     : https://prove2.me/theorems/f216f3dd-9957-5252-b96b-c82656bc90fd
-- title:
--   P2 M Global Theory Mem Top large  and 8c3820c4d570: P2 M Global Theory Mem Top large  and 8c3820c4d570
-- statement:
--   The P2 M Global Theory Mem Top large  and 8c3820c4d570 construction uses the P2 M Global Theory Mem Top large  and 8c3820c4d570 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FcLargeOfSup.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FcLargeOfSup.lean#L44-L46

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_6d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FcLargeOfSup
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top

theorem P2M_GlobalTheory_Mem_Top_large__and_8c3820c4d570 {K : Ctx} {p q : ∀ B : Base, Fr B.toPre → TwDat B → Prop} (hp : large₂ K p) (hq : large₂ K q) :
    large₂ K fun B f T => p B f T ∧ q B f T := by sorry

alias «GlobalTheory».«Mem».«Top».«large₂».«and» := P2M_GlobalTheory_Mem_Top_large__and_8c3820c4d570
