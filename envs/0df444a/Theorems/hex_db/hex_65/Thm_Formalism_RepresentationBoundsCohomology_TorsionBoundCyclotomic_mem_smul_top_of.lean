-- Prove2me | Theorems.hex_db.hex_65.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mem_smul_top_of
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_smul_top_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:00:51.944278+00:00
-- url     : https://prove2.me/theorems/db652d17-775b-405b-970d-53b79fd6ae91
-- title:
--   Torsion Bound Cyclotomic: mem smul top of
-- statement:
--   The Torsion Bound Cyclotomic construction uses the mem smul top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L123-L129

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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_smul_top_of (J : Ideal As) (v : Fin r → As) (h : ∀ j, v j ∈ J) :
    v ∈ J • (⊤ : Submodule As (Fin r → As)) := by sorry
