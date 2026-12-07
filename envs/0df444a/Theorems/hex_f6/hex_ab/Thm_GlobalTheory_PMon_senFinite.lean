-- Prove2me | Theorems.hex_f6.hex_ab.Thm_GlobalTheory_PMon_senFinite
-- name    : GlobalTheory.PMon.senFinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:55.088738+00:00
-- url     : https://prove2.me/theorems/f6abc13a-9fd3-4eae-9df8-91a508831f76
-- title:
--   PMon: sen Finite
-- statement:
--   The PMon construction uses the sen Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenAdmissibleRepresentationFiniteInertia.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenAdmissibleRepresentationFiniteInertia.lean#L11-L11

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
import Definitions.hex_35.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfMemInertia
import Definitions.hex_c7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenAdmissibleRepresentationFiniteInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.senFinite : SenFinite := by sorry
