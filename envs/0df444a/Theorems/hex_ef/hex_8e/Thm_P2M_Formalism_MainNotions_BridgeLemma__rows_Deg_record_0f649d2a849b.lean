-- Prove2me | Theorems.hex_ef.hex_8e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Deg_record_0f649d2a849b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Deg_record_0f649d2a849b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:28:46.367128+00:00
-- url     : https://prove2.me/theorems/ef8e08fe-a72e-5e43-9659-5fbdca1ccfb1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Deg record 0f649d2a849b: P2 M Formalism Main Notions Bridge Lemma  rows Deg record 0f649d2a849b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Deg record 0f649d2a849b construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Deg record 0f649d2a849b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L347-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L347-L388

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Deg_record_0f649d2a849b (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (hK : rows_KBound Y c)
    (hc1 : 1 ≤ c) (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ D.R.k)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) +
      (C2 * (D.R.m : ℝ) ^ 2 + C2 * (D.R.m : ℝ) ^ 4 * 2) / 2 + 12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1)) :
    RowBound X Y (clsDeg X s) (rows_degB D large₂ u c Ca C2 Ch s) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Deg_record» := P2M_Formalism_MainNotions_BridgeLemma__rows_Deg_record_0f649d2a849b
