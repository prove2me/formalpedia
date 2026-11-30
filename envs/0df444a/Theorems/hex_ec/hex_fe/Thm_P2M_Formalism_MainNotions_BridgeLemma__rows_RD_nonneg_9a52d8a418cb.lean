-- Prove2me | Theorems.hex_ec.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RD_nonneg_9a52d8a418cb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_RD_nonneg_9a52d8a418cb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:10.274482+00:00
-- url     : https://prove2.me/theorems/ecfece7d-2732-5af2-98d3-2d377a90fe77
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows RD nonneg 9a52d8a418cb: P2 M Formalism Main Notions Bridge Lemma  rows RD nonneg 9a52d8a418cb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows RD nonneg 9a52d8a418cb construction uses the P2 M Formalism Main Notions Bridge Lemma  rows RD nonneg 9a52d8a418cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L331-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L331-L345

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_RD_nonneg_9a52d8a418cb (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) :
    0 ≤ rows_RD D large₂ u c Ca C2 Ch s := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_RD_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_RD_nonneg_9a52d8a418cb
