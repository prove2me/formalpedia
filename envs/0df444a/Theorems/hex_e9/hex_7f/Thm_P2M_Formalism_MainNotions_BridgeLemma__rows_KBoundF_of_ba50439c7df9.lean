-- Prove2me | Theorems.hex_e9.hex_7f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KBoundF_of_ba50439c7df9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_KBoundF_of_ba50439c7df9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:17.121607+00:00
-- url     : https://prove2.me/theorems/e97f38e2-d8ce-5721-9da3-689072294843
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows KBound F of ba50439c7df9: P2 M Formalism Main Notions Bridge Lemma  rows KBound F of ba50439c7df9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows KBound F of ba50439c7df9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows KBound F of ba50439c7df9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L167-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L167-L177

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_KBoundF_of_ba50439c7df9 (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) : rows_KBoundF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_KBoundF_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_KBoundF_of_ba50439c7df9
