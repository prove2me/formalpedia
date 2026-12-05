-- Prove2me | Theorems.hex_ea.hex_98.Thm_GlobalTheory_T_exists_compact_annihilator_finiteAdeles_stdChar
-- name    : GlobalTheory.T.exists_compact_annihilator_finiteAdeles_stdChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:14:20.273412+00:00
-- url     : https://prove2.me/theorems/ea98a2ee-ad3d-5238-9709-f79c5049c6f4
-- title:
--   T: exists compact annihilator finite Adeles std Char
-- statement:
--   The T construction uses the exists compact annihilator finite Adeles std Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompactAnnihilatorFiniteAdelesStdCharStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompactAnnihilatorFiniteAdelesStdCharStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactAnnihilatorFiniteAdelesStdChar
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_15.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactAnnihilatorFiniteAdelesStdCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compact_annihilator_finiteAdeles_stdChar : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ O ∈ nhds (0 : Af D.host.F), ∃ K : Set (Af D.host.F), IsCompact K ∧ ∀ x : Af D.host.F, (∀ t ∈ O, ψ (pairA D.host.F 0 (t * x)) = 1) → x ∈ K := by sorry
