-- Prove2me | Theorems.hex_ed.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_exponential_eq_ite
-- name    : Formalism.L2.FormalSeriesBounds.VP.linear_coeff_exponential_eq_ite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:19:11.919283+00:00
-- url     : https://prove2.me/theorems/eda21176-0f27-4ebc-a617-458c43e1e532
-- title:
--   VP: linear coeff exponential eq ite
-- statement:
--   The VP construction uses the linear coeff exponential eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L81-L88

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
variable {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)

theorem Formalism.L2.FormalSeriesBounds.VP.linear_coeff_exponential_eq_ite (m j : Fin dd) : lin1 (e Y m) j = if m = j then 1 else 0 := by sorry
