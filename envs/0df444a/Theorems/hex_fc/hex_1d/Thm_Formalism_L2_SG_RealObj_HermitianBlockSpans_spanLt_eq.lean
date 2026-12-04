-- Prove2me | Theorems.hex_fc.hex_1d.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_spanLt_eq
-- name    : Formalism.L2.SG.RealObj.HermitianBlockSpans.spanLt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:36:48.561548+00:00
-- url     : https://prove2.me/theorems/fc1d0e6a-936c-50cb-8e9f-4af476d9b7a4
-- title:
--   Hermitian Block Spans: span Lt eq
-- statement:
--   The Hermitian Block Spans construction uses the span Lt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L43-L52

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r : ℕ}

theorem Formalism.L2.SG.RealObj.HermitianBlockSpans.spanLt_eq (e : Fin r → Fin n → ℂ) {a : ℕ} (ha : a ≤ r) :
    spanLt e a = Submodule.span ℂ (Set.range fun c : Fin a => e (Fin.castLE ha c)) := by sorry
