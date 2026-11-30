-- Prove2me | Theorems.hex_fd.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__weightRatio_nonneg_8efc597ba692
-- name    : P2M_Formalism_MainNotions_BridgeLemma__weightRatio_nonneg_8efc597ba692
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:09:35.059447+00:00
-- url     : https://prove2.me/theorems/fd4b678f-3041-4f29-b247-8cfe30599ec2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  weight Ratio nonneg 8efc597ba692: P2 M Formalism Main Notions Bridge Lemma  weight Ratio nonneg 8efc597ba692
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  weight Ratio nonneg 8efc597ba692 construction uses the P2 M Formalism Main Notions Bridge Lemma  weight Ratio nonneg 8efc597ba692 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L131-L132

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_a1.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneN
import Definitions.hex_36.hex_cf.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneA
import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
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

theorem P2M_Formalism_MainNotions_BridgeLemma__weightRatio_nonneg_8efc597ba692 (D : D7) (hg : 0 ≤ gg D) (u u' : D.what₂.Word) : 0 ≤ wordPairWeightRatio D u u' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«weightRatio_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__weightRatio_nonneg_8efc597ba692
