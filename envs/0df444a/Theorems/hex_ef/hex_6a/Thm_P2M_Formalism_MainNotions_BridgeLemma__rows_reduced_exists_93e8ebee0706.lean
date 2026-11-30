-- Prove2me | Theorems.hex_ef.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_reduced_exists_93e8ebee0706
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_reduced_exists_93e8ebee0706
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:16.074632+00:00
-- url     : https://prove2.me/theorems/ef6a08d4-3c6e-584c-acbc-37cf80567332
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows reduced exists 93e8ebee0706: P2 M Formalism Main Notions Bridge Lemma  rows reduced exists 93e8ebee0706
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows reduced exists 93e8ebee0706 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows reduced exists 93e8ebee0706 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L199-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L199-L213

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_reduced_exists_93e8ebee0706 {C' Cl Cg cb Cu cT CT C0 A C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) :
    ∃ Z : GramM D, ZEquiv (termGramMatrix X t) Z ∧
      ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
        ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ HHZ D large₂.sc.b C (termGramMatrix X t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_reduced_exists» := P2M_Formalism_MainNotions_BridgeLemma__rows_reduced_exists_93e8ebee0706
