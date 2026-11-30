-- Prove2me | Theorems.hex_fd.hex_cf.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_low
-- name    : GlobalTheory.CompanionTheory.IwUnit.theta_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:25:33.254705+00:00
-- url     : https://prove2.me/theorems/fdcfeea8-7c93-5bed-b959-65616792f4d9
-- title:
--   Iw Unit: theta low
-- statement:
--   The Iw Unit construction uses the theta low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L168-L177

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwUnit.theta_low (σ : L →+* L) {g : GL (Fin n) L} (hg : g ∈ (lowSub : Subgroup (GL (Fin n) L))) :
    theta σ g ∈ (lowSub : Subgroup (GL (Fin n) L)) := by sorry
