-- Prove2me | Theorems.hex_fb.hex_04.Thm_GlobalTheory_SepReal_orbit_sub_le
-- name    : GlobalTheory.SepReal.orbit_sub_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:02:39.18395+00:00
-- url     : https://prove2.me/theorems/fb0423a0-633e-5882-b78a-b8e5575437d5
-- title:
--   Sep Real: orbit sub le
-- statement:
--   The Sep Real construction uses the orbit sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLeOfNeighbourhoodVolume.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLeOfNeighbourhoodVolume.lean#L36-L68

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FormalDegreeLeOfNeighbourhoodVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open scoped ContDiff
open GlobalTheory GlobalTheory.SepReal

theorem GlobalTheory.SepReal.orbit_sub_le {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Mat m → (H →L[ℂ] H)} (hπ : IsURepOn (Formalism.MainNotions.S.UJset ε) π) {X : Mat m}
    (hX : X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε)) {v : H} (hv : SmV (GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε)) π v) :
    ‖π (NormedSpace.exp X) v - v‖ ≤ ‖dR π X v‖ := by sorry
