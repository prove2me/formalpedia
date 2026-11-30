-- Prove2me | Theorems.hex_e9.hex_c9.Thm_Formalism_L2_G_Pend_coeff_one_subst
-- name    : Formalism.L2.G.Pend.coeff_one_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:43:23.403386+00:00
-- url     : https://prove2.me/theorems/e9c932d6-817b-5cdf-9874-d9fab87c2fc6
-- title:
--   Pend: coeff one subst
-- statement:
--   The Pend construction uses the coeff one subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L325-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L325-L334

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem Formalism.L2.G.Pend.coeff_one_subst {R : Type*} [CommRing R] (a f : PowerSeries R) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst a f) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 a := by sorry
