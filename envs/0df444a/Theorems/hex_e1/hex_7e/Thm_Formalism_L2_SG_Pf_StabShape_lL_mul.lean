-- Prove2me | Theorems.hex_e1.hex_7e.Thm_Formalism_L2_SG_Pf_StabShape_lL_mul
-- name    : Formalism.L2.SG.Pf.StabShape.lL_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:59.339559+00:00
-- url     : https://prove2.me/theorems/e17efe27-f5f4-5053-b3a0-364cf9fd7dfe
-- title:
--   Stab Shape: l L mul
-- statement:
--   The Stab Shape construction uses the l L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L22-L32

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {E K : Type*} [Field E] [CommRing K] {r : ℕ}

theorem Formalism.L2.SG.Pf.StabShape.lL_mul (ι : E →+* K) (cj : K →+* K) (Dd : Fin (r + 1) → K) (hD : ∀ i, IsUnit (Dd i))
    (a a' : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : lL ι cj Dd (a * a') = lL ι cj Dd a * lL ι cj Dd a' := by sorry
