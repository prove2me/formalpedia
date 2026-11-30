-- Prove2me | Theorems.hex_f9.hex_aa.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_ND_record_e1cbed0efa72
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_ND_record_e1cbed0efa72
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:09.148991+00:00
-- url     : https://prove2.me/theorems/f9aa287e-2ba1-5202-a015-dc69937b4775
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows ND record e1cbed0efa72: P2 M Formalism Main Notions Bridge Lemma  rows ND record e1cbed0efa72
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows ND record e1cbed0efa72 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows ND record e1cbed0efa72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L324-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L324-L365

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_ND_record_e1cbed0efa72 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ D.R.k)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1)) :
    RowBound X Y (clsND X s) (rows_ndB D large₂ u u' c Ch δ s) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_ND_record» := P2M_Formalism_MainNotions_BridgeLemma__rows_ND_record_e1cbed0efa72
