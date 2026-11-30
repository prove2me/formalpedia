-- Prove2me | Theorems.hex_f4.hex_e3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:17.506663+00:00
-- url     : https://prove2.me/theorems/f4e388bd-9e75-5b1e-a74e-3c1a81458ced
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows rho F pos ae2191b27c4a: P2 M Formalism Main Notions Bridge Lemma  rows rho F pos ae2191b27c4a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows rho F pos ae2191b27c4a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows rho F pos ae2191b27c4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L69-L71

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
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
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a (hrd : 0 < D.host.rdE) (a : Fin (D.R.rS + 1)) : 0 < rhoF D a := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_rhoF_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a
