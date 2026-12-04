-- Prove2me | Theorems.hex_dc.hex_5e.Thm_P2M_Formalism_L2_Col_localization_map__e878b73b8f00
-- name    : P2M_Formalism_L2_Col_localization_map__e878b73b8f00
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:18.070596+00:00
-- url     : https://prove2.me/theorems/dc5e7fb5-442c-5622-abec-f2e407e0d89f
-- title:
--   P2 M Formalism L2 Col localization map  e878b73b8f00: P2 M Formalism L2 Col localization map  e878b73b8f00
-- statement:
--   The P2 M Formalism L2 Col localization map  e878b73b8f00 construction uses the P2 M Formalism L2 Col localization map  e878b73b8f00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L26-L47

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] {V V' : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem P2M_Formalism_L2_Col_localization_map__e878b73b8f00 (p : Ideal (𝓞 K)) [p.IsPrime] (f : V →ₗ[K] V') (A : Submodule (𝓞 K) V) :
    localization₂ p (A.map (f.restrictScalars (𝓞 K))) = (localization₂ p A).map (f.restrictScalars (𝓞 K)) := by sorry

alias «Formalism».«L2».«Col».«localization_map₃» := P2M_Formalism_L2_Col_localization_map__e878b73b8f00
