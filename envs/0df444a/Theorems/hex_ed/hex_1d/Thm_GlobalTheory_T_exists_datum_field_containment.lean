-- Prove2me | Theorems.hex_ed.hex_1d.Thm_GlobalTheory_T_exists_datum_field_containment
-- name    : GlobalTheory.T.exists_datum_field_containment
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:57:33.675061+00:00
-- url     : https://prove2.me/theorems/ed1d6239-4e1f-5238-bbe8-9da69119346c
-- title:
--   T: exists datum field containment
-- statement:
--   The T construction uses the exists datum field containment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumFieldContainmentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumFieldContainmentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainment
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_datum_field_containment : ∀ (D : D7) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K → ∃ D' : D7, D'.R = D.R ∧ HEq D'.host D.host ∧ K ≤ GlobalTheory.ShFam.fieldLL D' := by sorry
