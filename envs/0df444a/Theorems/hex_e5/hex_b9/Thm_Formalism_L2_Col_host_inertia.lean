-- Prove2me | Theorems.hex_e5.hex_b9.Thm_Formalism_L2_Col_host_inertia
-- name    : Formalism.L2.Col.host_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:55:22.971269+00:00
-- url     : https://prove2.me/theorems/e5b92c4b-bccd-5d7c-a45e-967d3b95c8d7
-- title:
--   Col: host inertia
-- statement:
--   The Col construction uses the host inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L403-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L403-L434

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

theorem Formalism.L2.Col.host_inertia {R : Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (c : 𝓞 H.EQ → 𝓞 H.EQ)
    (hc : ∀ x, ((c x : 𝓞 H.EQ) : H.EQ) = cLL ι H.EQ (x : H.EQ))
    (P1 : Ideal (𝓞 H.EQ)) (hP1 : P1.IsPrime) (hP0 : P1 ≠ ⊥) : ¬ ∀ x, c x - x ∈ P1 := by sorry
