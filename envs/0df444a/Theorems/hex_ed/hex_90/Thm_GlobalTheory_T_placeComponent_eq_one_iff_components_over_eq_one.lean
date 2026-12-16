-- Prove2me | Theorems.hex_ed.hex_90.Thm_GlobalTheory_T_placeComponent_eq_one_iff_components_over_eq_one
-- name    : GlobalTheory.T.placeComponent_eq_one_iff_components_over_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:06:49.764329+00:00
-- url     : https://prove2.me/theorems/ed90a8b7-7587-53d0-ab5b-ed7b6be949e1
-- title:
--   T: place Component eq one iff components over eq one
-- statement:
--   The T construction uses the place Component eq one iff components over eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceComponentEqOneIffComponentsOverEqOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceComponentEqOneIffComponentsOverEqOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOne
import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.placeComponent_eq_one_iff_components_over_eq_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (z : AfE F E), Formalism.UG.prV (E := E) v z = 1 ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v → GlobalTheory.Mem.Col2.afIso F E z P = 1 := by sorry
