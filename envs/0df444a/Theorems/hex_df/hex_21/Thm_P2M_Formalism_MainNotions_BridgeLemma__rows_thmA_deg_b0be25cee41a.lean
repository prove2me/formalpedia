-- Prove2me | Theorems.hex_df.hex_21.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_deg_b0be25cee41a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_deg_b0be25cee41a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:13.779861+00:00
-- url     : https://prove2.me/theorems/df213f9f-ba4d-5f0d-8998-de29ebf51d7d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows thm A deg b0be25cee41a: P2 M Formalism Main Notions Bridge Lemma  rows thm A deg b0be25cee41a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows thm A deg b0be25cee41a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows thm A deg b0be25cee41a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L134-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L134-L149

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
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_deg_b0be25cee41a (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (hG0 : @LatticeDeterminantFactorization D X u u') (hrd : 0 < D.host.rdE)
    (p : D.s.Pair u u') (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p)
    (hnd : ¬ ndP X p) :
    pairDeterminant X p ≤ rows_DeD D u u' (D.s.s0 p) (termGramMatrix X (D.s.pfst p)) (termGramMatrix X (D.s.psnd p)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_thmA_deg» := P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_deg_b0be25cee41a
