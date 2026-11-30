-- Prove2me | Theorems.hex_e2.hex_4a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_degB_le_2fe1ccf42776
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_degB_le_2fe1ccf42776
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:28:13.084949+00:00
-- url     : https://prove2.me/theorems/e24aa3c1-a6a4-50f9-b780-9f38a50202d1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows deg B le 2fe1ccf42776: P2 M Formalism Main Notions Bridge Lemma  rows deg B le 2fe1ccf42776
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows deg B le 2fe1ccf42776 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows deg B le 2fe1ccf42776 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L44-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L44-L115

import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_degB_le_2fe1ccf42776 {C' Cl Cg cb Cu cT CT C0 A c Ca C2 Ch C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hc : 0 ≤ c) (hcC : c ≤ C) (hC1 : 1 ≤ C)
    (hC : 4 + (c ^ 2 + 2 * max (Ch - c) 0) * (6 * c + 2) ≤ C ^ 2) (hC2 : 2 * C2 ≤ C) (hCa : |Ca| ≤ C) (s : ℕ) :
    rows_degB D large₂ u c Ca C2 Ch s ≤
      LatticeSumBounds.degRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_degB_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_degB_le_2fe1ccf42776
