-- Prove2me | Theorems.hex_ff.hex_67.Thm_GroundTheory_Global_extensionEmbedding_algebraMap_apply
-- name    : GroundTheory.Global.extensionEmbedding_algebraMap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:11.578405+00:00
-- url     : https://prove2.me/theorems/ff679339-4acb-595e-857e-22dd8b044db7
-- title:
--   Global: extension Embedding algebra Map apply
-- statement:
--   The Global construction uses the extension Embedding algebra Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L51-L53

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
omit [NumberField K]

theorem GroundTheory.Global.extensionEmbedding_algebraMap_apply (k : K) (w : InfinitePlace K) :
    extensionEmbedding w (algebraMap K (InfiniteAdeleRing K) k w) = w.embedding k := by sorry
