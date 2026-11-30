-- Prove2me | Theorems.hex_e1.hex_25.Thm_Formalism_RepresentationBoundsCohomology_N1_aeval_mem
-- name    : Formalism.RepresentationBoundsCohomology.N1.aeval_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:04:51.231274+00:00
-- url     : https://prove2.me/theorems/e125f346-7150-4dec-ab0d-0c2542e8d3fa
-- title:
--   N1: aeval mem
-- statement:
--   The N1 construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/AffineLineLocalAcyclicityOfStrictHenselianPoints.lean#L101-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/AffineLineLocalAcyclicityOfStrictHenselianPoints.lean#L101-L117

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
variable {O : Type} [CommRing O] {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M']
  [Module O M']

theorem Formalism.RepresentationBoundsCohomology.N1.aeval_mem (T : Submodule O M) (g : M →ₗ[O] M) (h : ∀ d ∈ T, g d ∈ T)
    (q : Polynomial O) (d : M) (hd : d ∈ T) : Polynomial.aeval g q d ∈ T := by sorry
