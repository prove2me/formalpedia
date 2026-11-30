-- Prove2me | Theorems.hex_ef.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_integral
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:02.613125+00:00
-- url     : https://prove2.me/theorems/ef3c7537-dd81-51f9-85e5-517d8e502613
-- title:
--   Fun Eq: triple multiplication integral
-- statement:
--   The Fun Eq construction uses the triple multiplication integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/TripleMultiplicationConstantCoeff.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/TripleMultiplicationConstantCoeff.lean#L83-L84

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

theorem Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_integral (G : FGLaw C dd) (hF : ∀ i, IntS V (G.F i)) (n : ℕ) (k : Fin dd) : IntS V (m3 G n k) := by sorry
