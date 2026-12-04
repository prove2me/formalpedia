-- Prove2me | Theorems.hex_f9.hex_54.Thm_Formalism_L2_SG_KappaOffDiagonal_kppTermZero_of_cut
-- name    : Formalism.L2.SG.KappaOffDiagonal.kppTermZero_of_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:06:58.207858+00:00
-- url     : https://prove2.me/theorems/f954b62d-aaa1-5da7-b5be-9dad62f55249
-- title:
--   Kappa Off Diagonal: kpp Term Zero of cut
-- statement:
--   The Kappa Off Diagonal construction uses the kpp Term Zero of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KappaOffDiagonal.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KappaOffDiagonal.lean#L95-L110

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KappaOffDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem Formalism.L2.SG.KappaOffDiagonal.kppTermZero_of_cut (hRR : RelRepC) (hCov : CovRepC) (hSch : SchurNFC) (hV : LemmaVC)
    (Y : Full X) {u u' : D.what₂.Word} (hw : ∀ τ, uS D u τ ≠ uS D u' τ)
    (hF : FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hI : OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    Formalism.L2.SG.RowsOther.KppTermZero (Y.tO u u') := by sorry
