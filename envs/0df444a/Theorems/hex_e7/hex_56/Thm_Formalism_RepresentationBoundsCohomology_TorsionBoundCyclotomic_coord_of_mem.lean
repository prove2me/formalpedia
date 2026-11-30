-- Prove2me | Theorems.hex_e7.hex_56.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_coord_of_mem
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.coord_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:59:34.530803+00:00
-- url     : https://prove2.me/theorems/e756af6e-452a-5937-a8d5-18c57dc30796
-- title:
--   Torsion Bound Cyclotomic: coord of mem
-- statement:
--   The Torsion Bound Cyclotomic construction uses the coord of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L131-L137

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
variable {As : Type} [CommRing As] {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.coord_of_mem (J : Ideal As) (v : Fin r → As)
    (h : v ∈ J • (⊤ : Submodule As (Fin r → As))) (j : Fin r) : v j ∈ J := by sorry
