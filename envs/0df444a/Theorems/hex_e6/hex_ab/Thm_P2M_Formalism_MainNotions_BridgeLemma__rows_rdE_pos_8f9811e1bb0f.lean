-- Prove2me | Theorems.hex_e6.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rdE_pos_8f9811e1bb0f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_rdE_pos_8f9811e1bb0f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:16.520916+00:00
-- url     : https://prove2.me/theorems/e6ab6db0-5073-57c6-8d0a-f919b6407958
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows rd E pos 8f9811e1bb0f: P2 M Formalism Main Notions Bridge Lemma  rows rd E pos 8f9811e1bb0f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows rd E pos 8f9811e1bb0f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows rd E pos 8f9811e1bb0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsFinal.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsFinal.lean#L18-L20

import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_rdE_pos_8f9811e1bb0f (D : D7) : 0 < D.host.rdE := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_rdE_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_rdE_pos_8f9811e1bb0f
