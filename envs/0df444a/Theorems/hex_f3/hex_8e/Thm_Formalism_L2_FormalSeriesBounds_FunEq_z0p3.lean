-- Prove2me | Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.z0p3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:56:54.486081+00:00
-- url     : https://prove2.me/theorems/f38e7215-d314-5a94-b0eb-f1f84933a09b
-- title:
--   Fun Eq: z0p3
-- statement:
--   The Fun Eq construction uses the z0p3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/TripleMultiplicationConstantCoeff.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/TripleMultiplicationConstantCoeff.lean#L19-L21

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FunEq.z0p3 (k : Fin 3) : ∀ j, constantCoeff ((p3 k : Pt C 3 dd) j) = 0 := by sorry
