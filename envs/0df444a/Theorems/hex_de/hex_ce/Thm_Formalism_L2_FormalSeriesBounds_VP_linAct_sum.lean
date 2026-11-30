-- Prove2me | Theorems.hex_de.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_VP_linAct_sum
-- name    : Formalism.L2.FormalSeriesBounds.VP.linAct_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:48.062245+00:00
-- url     : https://prove2.me/theorems/dece69ee-ed47-4456-bc4d-89d4b675933c
-- title:
--   VP: lin Act sum
-- statement:
--   The VP construction uses the lin Act sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieValK.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieValK.lean#L119-L123

import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK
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
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.VP.linAct_sum {ι : Type} (φ : Pt C 1 dd) (s : Finset ι) (x : ι → Fin dd → C) :
    linAct φ (∑ c ∈ s, x c) = ∑ c ∈ s, linAct φ (x c) := by sorry
