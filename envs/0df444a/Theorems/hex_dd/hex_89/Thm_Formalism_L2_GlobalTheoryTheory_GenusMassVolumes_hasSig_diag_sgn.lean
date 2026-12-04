-- Prove2me | Theorems.hex_dd.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_hasSig_diag_sgn
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.hasSig_diag_sgn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:56:05.648834+00:00
-- url     : https://prove2.me/theorems/dd89ae72-f7d0-59e1-81a6-6810e3e1e1cc
-- title:
--   Genus Mass Volumes: has Sig diag sgn
-- statement:
--   The Genus Mass Volumes construction uses the has Sig diag sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L104-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L104-L150

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.hasSig_diag_sgn {N : ℕ} (d : Fin N → Bool) (q : ℕ)
    (hq : (Finset.univ.filter (fun i => d i = true)).card = q) :
    Formalism.UG.HasSignature (Matrix.diagonal fun i : Fin N => (Formalism.BasicNotions.Examples₂.sgn (d i) : ℂ)) (N - q) q := by sorry
