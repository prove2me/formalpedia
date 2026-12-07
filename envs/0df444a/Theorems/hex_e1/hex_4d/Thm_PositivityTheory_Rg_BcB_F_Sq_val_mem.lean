-- Prove2me | Theorems.hex_e1.hex_4d.Thm_PositivityTheory_Rg_BcB_F_Sq_val_mem
-- name    : PositivityTheory.Rg.BcB.F.Sq.val_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:29.775709+00:00
-- url     : https://prove2.me/theorems/e14d24bf-7e6b-533c-a873-dbbd5753c9bc
-- title:
--   Sq: val mem
-- statement:
--   The Sq construction uses the val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/AdjKer0.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/AdjKer0.lean#L20-L21

import Definitions.hex_05.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdjKer0
import Definitions.hex_c8.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_IntSmooth
import Definitions.hex_97.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_AdjKer0
import Theorems.hex_8c.hex_f2.Thm_Formalism_L2_DIV_CoF_val_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.BcB.F.Sq

theorem PositivityTheory.Rg.BcB.F.Sq.val_mem {n : ℕ} (y : G n) : y.val ∈ GLs n := by sorry
