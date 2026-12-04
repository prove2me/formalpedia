-- Prove2me | Theorems.hex_e5.hex_d8.Thm_GlobalTheory_PMon_RestrScalars_fr_comm_pow
-- name    : GlobalTheory.PMon.RestrScalars.fr_comm_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:50:04.33865+00:00
-- url     : https://prove2.me/theorems/e5d88e2e-21ab-5676-b77a-7d13511f587f
-- title:
--   Restr Scalars: fr comm pow
-- statement:
--   The Restr Scalars construction uses the fr comm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilRestrictionUnramifiedFrobeniusConjugates.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilRestrictionUnramifiedFrobeniusConjugates.lean#L16-L18

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedExtFixedFieldFrobeniusPowDegreeStatement
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.RestrScalars.fr_comm_pow (l : ℕ) [Fact l.Prime] (a b : ℕ) (x : ↥(MaximalUnramifiedExtension l)) : fr l a (fr l b x) = fr l b (fr l a x) := by sorry
