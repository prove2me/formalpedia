-- Prove2me | Theorems.hex_f5.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:17:40.737128+00:00
-- url     : https://prove2.me/theorems/f58735fe-6556-502e-8f95-82daf5e89aba
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows HHZ mono fabf32d20af6: P2 M Formalism Main Notions Bridge Lemma  rows HHZ mono fabf32d20af6
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows HHZ mono fabf32d20af6 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows HHZ mono fabf32d20af6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L64-L88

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6 (large₂ : SizeData₂ D) (hrd : 0 < D.host.rdE) {c' c : ℝ} (h1 : c' ≤ c) (h2 : 2 ≤ c + c') (Z : GramM D) :
    HHZ D large₂.sc.b c' Z ≤ HHZ D large₂.sc.b c Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_HHZ_mono» := P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6
