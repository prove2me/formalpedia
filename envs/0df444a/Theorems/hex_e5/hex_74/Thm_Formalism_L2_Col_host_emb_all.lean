-- Prove2me | Theorems.hex_e5.hex_74.Thm_Formalism_L2_Col_host_emb_all
-- name    : Formalism.L2.Col.host_emb_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:30.335137+00:00
-- url     : https://prove2.me/theorems/e5744585-bf76-5de8-90cb-434059f77fc0
-- title:
--   Col: host emb all
-- statement:
--   The Col construction uses the host emb all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L156-L169

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
variable (ι : Qb →+* ℂ) (LL : Fld) [Normal ℚ LL] (hE : H.EQ ≤ LL)
include T

theorem Formalism.L2.Col.host_emb_all (φ : H.EQ →+* CoF ι LL) : ∃ g : R.Psi,
    (∀ x, φ x = tauCo ι hE (embQ H.toHostRaw g) x) ∨
      ∀ x, φ x = tauCo ι hE (embQ H.toHostRaw g) (cLL ι H.EQ x) := by sorry
