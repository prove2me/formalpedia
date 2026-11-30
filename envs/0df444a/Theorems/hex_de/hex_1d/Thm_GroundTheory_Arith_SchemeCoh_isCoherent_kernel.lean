-- Prove2me | Theorems.hex_de.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_kernel
-- name    : GroundTheory.Arith.SchemeCoh.isCoherent_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:32.487935+00:00
-- url     : https://prove2.me/theorems/de1d60fd-4ff0-58e1-ad34-1b5554345938
-- title:
--   Scheme Coh: is Coherent kernel
-- statement:
--   The Scheme Coh construction uses the is Coherent kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L430-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L430-L440

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {F G : X.Modules} (φ : F ⟶ G)

theorem GroundTheory.Arith.SchemeCoh.isCoherent_kernel [IsLocallyNoetherian X] (hF : IsCoherent F) [G.IsQuasicoherent] :
    IsCoherent (kernel φ) := by sorry
