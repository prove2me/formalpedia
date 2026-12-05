-- Prove2me | Theorems.hex_ed.hex_16.Thm_GlobalTheory_LoopC_RowGlue_glue_Lsub
-- name    : GlobalTheory.LoopC.RowGlue.glue_Lsub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:47:57.538388+00:00
-- url     : https://prove2.me/theorems/ed1649e4-98f7-5757-91b0-669ec914d7d0
-- title:
--   Row Glue: glue Lsub
-- statement:
--   The Row Glue construction uses the glue Lsub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L347-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L347-L357

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}

theorem GlobalTheory.LoopC.RowGlue.glue_Lsub (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    Lsub (XS D F0 ⊔ L ⊔ YS D) (lf D F0) = L ⊔ toO (hS D) F0.X := by sorry
