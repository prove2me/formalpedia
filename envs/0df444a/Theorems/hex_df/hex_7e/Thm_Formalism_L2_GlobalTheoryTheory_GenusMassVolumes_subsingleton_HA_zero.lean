-- Prove2me | Theorems.hex_df.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_subsingleton_HA_zero
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.subsingleton_HA_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:10:14.076126+00:00
-- url     : https://prove2.me/theorems/df7e81e3-5d60-55b1-9de2-df4ab3038224
-- title:
--   Genus Mass Volumes: subsingleton HA zero
-- statement:
--   The Genus Mass Volumes construction uses the subsingleton HA zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L58-L66

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.subsingleton_HA_zero {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hM : M = 0) : Subsingleton (HA R σ J) := by sorry
