-- Prove2me | Theorems.hex_fc.hex_c1.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mem_RStab_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.cj_mem_RStab_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:52:08.22988+00:00
-- url     : https://prove2.me/theorems/fcc1b3c6-5888-5e47-a678-6619f59d1981
-- title:
--   Frame Bound From Bessel Torus: cj mem RStab iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the cj mem RStab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L169-L172

import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
import Definitions.hex_15.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DMiMulVecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.cj_mem_RStab_iff (hκ : 0 < κ) (hτ : 0 < τ) (g a : Mx k r) :
    cj k r κ τ a ∈ RStab k r (cj k r κ τ g) ↔ a ∈ RStab k r g := by sorry
