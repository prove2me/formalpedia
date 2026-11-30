-- Prove2me | Theorems.hex_f5.hex_80.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_over_mul
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.over_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:39:53.612953+00:00
-- url     : https://prove2.me/theorems/f5807c95-1217-4197-a12d-fc5e135449d1
-- title:
--   Torsion Bound Cyclotomic: over mul
-- statement:
--   The Torsion Bound Cyclotomic construction uses the over mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L31-L35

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
variable {AA WC : Type} [CommRing AA] [CommRing WC] (ι : AA →+* WC) {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.over_mul {A B : Matrix (Fin r) (Fin r) WC} (hA : OverSub ι A) (hB : OverSub ι B) :
    OverSub ι (A * B) := by sorry
