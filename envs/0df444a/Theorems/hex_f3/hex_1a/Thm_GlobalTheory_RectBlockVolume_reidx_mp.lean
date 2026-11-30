-- Prove2me | Theorems.hex_f3.hex_1a.Thm_GlobalTheory_RectBlockVolume_reidx_mp
-- name    : GlobalTheory.RectBlockVolume.reidx_mp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:33:52.318909+00:00
-- url     : https://prove2.me/theorems/f31aed44-8bc8-56d9-85f8-5c8959d126a2
-- title:
--   Rect Block Volume: reidx mp
-- statement:
--   The Rect Block Volume construction uses the reidx mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L62-L70

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]

theorem GlobalTheory.RectBlockVolume.reidx_mp (r a' b' : ℕ) :
    MeasurePreserving (reidx (k := k) r a' b') (GlobalTheory.SplitWeil.volM ν (Fin r ⊕ Fin b') (Fin r ⊕ Fin a'))
      (GlobalTheory.SplitWeil.volM ν (Fin (r + b')) (Fin (r + a'))) := by sorry
