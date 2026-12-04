-- Prove2me | Theorems.hex_eb.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_low_ranks
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_low_ranks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:28.392311+00:00
-- url     : https://prove2.me/theorems/eb4d7a30-94af-5335-a66d-26527bff3134
-- title:
--   Genus Mass Volumes: volume mass of low ranks
-- statement:
--   The Genus Mass Volumes construction uses the volume mass of low ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L103-L105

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
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_low_ranks (D : D7) (hT : VolTie D) (hV : VolRatioTrue D) (hI1 : ClassItemsAt D 1)
    (hI2 : ClassItemsAt D 2) : VolumeEqMass₂ D := by sorry
