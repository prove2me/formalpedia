-- Prove2me | Theorems.hex_e4.hex_97.Thm_Formalism_IndefR_Eqv_atH_mul
-- name    : Formalism.IndefR.Eqv.atH_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:06:55.827193+00:00
-- url     : https://prove2.me/theorems/e4970054-a79f-58ab-b63a-96c5f487dec0
-- title:
--   Eqv: at H mul
-- statement:
--   The Eqv construction uses the at H mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L71-L77

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)

theorem Formalism.IndefR.Eqv.atH_mul (τ : D.what₂.Tau) {g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) (hg' : g'ᴴ * gramAt D V τ * g' = gramAt D V τ) :
    atH D V τ (g * g') (unitary_mul D V τ hg hg') = atH D V τ g hg * atH D V τ g' hg' := by sorry
