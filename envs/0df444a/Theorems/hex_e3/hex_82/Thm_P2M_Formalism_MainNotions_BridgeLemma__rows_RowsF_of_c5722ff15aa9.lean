-- Prove2me | Theorems.hex_e3.hex_82.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:20.054384+00:00
-- url     : https://prove2.me/theorems/e382a7ac-c37d-5fb0-8ca0-f955f9d440fa
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Rows F of c5722ff15aa9: P2 M Formalism Main Notions Bridge Lemma  rows Rows F of c5722ff15aa9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Rows F of c5722ff15aa9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Rows F of c5722ff15aa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L155-L164

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9 (h1 : rows_NDF Fm C1 X Y) (h2 : rows_DegF Fm C1 X Y) (h3 : rows_OneF Fm C1 X Y) :
    RowsF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_RowsF_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9
