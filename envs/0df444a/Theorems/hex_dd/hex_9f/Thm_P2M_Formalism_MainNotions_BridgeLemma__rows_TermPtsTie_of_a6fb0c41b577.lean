-- Prove2me | Theorems.hex_dd.hex_9f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_TermPtsTie_of_a6fb0c41b577
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_TermPtsTie_of_a6fb0c41b577
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:52.390366+00:00
-- url     : https://prove2.me/theorems/dd9fb95e-fcf0-5de2-a5a7-f1809238223c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Term Pts Tie of a6fb0c41b577: P2 M Formalism Main Notions Bridge Lemma  rows Term Pts Tie of a6fb0c41b577
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Term Pts Tie of a6fb0c41b577 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Term Pts Tie of a6fb0c41b577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L64-L83

import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_TermPtsTie_of_a6fb0c41b577 (hrd : 0 < D.host.rdE) (hN : wordPairNormRelation X u u') : TermPtsTie X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_TermPtsTie_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_TermPtsTie_of_a6fb0c41b577
