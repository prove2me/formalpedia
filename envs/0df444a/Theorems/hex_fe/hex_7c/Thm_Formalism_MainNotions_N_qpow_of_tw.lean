-- Prove2me | Theorems.hex_fe.hex_7c.Thm_Formalism_MainNotions_N_qpow_of_tw
-- name    : Formalism.MainNotions.N.qpow_of_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:56:46.691065+00:00
-- url     : https://prove2.me/theorems/fe7c564b-622b-5ca3-844d-fd617f5b93eb
-- title:
--   N: qpow of tw
-- statement:
--   The N construction uses the qpow of tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QpowOfTw.lean#L15-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QpowOfTw.lean#L15-L71

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_9a.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_QpowOfTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N

theorem Formalism.MainNotions.N.qpow_of_tw (hW : WildTriv) (D : D7) (i : D.nd.Loc) :
    ∀ v ∈ D.nd.Q i, ∀ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v),
      ∃ n : ℕ, D.nd.chi i 1 g = D.nd.chi i 1 (D.nd.gam0 i v) ^ n := by sorry
