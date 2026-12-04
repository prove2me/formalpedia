-- Prove2me | Theorems.hex_ee.hex_52.Thm_GlobalTheory_GoodSS_Idem_goodProjW_idem
-- name    : GlobalTheory.GoodSS.Idem.goodProjW_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:49.820581+00:00
-- url     : https://prove2.me/theorems/ee520571-59bc-5603-bb13-6abd7387b0ac
-- title:
--   Idem: good Proj W idem
-- statement:
--   The Idem construction uses the good Proj W idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorFormsIdempotent.lean#L17-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorFormsIdempotent.lean#L17-L65

import Mathlib
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_1a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms NumberField Polynomial Formalism.IndefR.NX
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GoodSS GlobalTheory.GoodSS.Idem

theorem GlobalTheory.GoodSS.Idem.goodProjW_idem : ∀ (D : D7) (S : RatDat D.ntw) (j : ℕ), D.ntw.Tw →
    goodProjW S j D.nexp.eLL0 * goodProjW S j D.nexp.eLL0 = goodProjW S j D.nexp.eLL0 := by sorry
