-- Prove2me | Theorems.hex_dc.hex_ec.Thm_Formalism_HermitianLattices_Ext_L3_BallC_mem_ell
-- name    : Formalism.HermitianLattices.Ext.L3.BallC.mem_ell
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:44:49.303798+00:00
-- url     : https://prove2.me/theorems/dcecc4d7-b30c-4c56-8d62-68f63cb92cab
-- title:
--   Ball C: mem ell
-- statement:
--   The Ball C construction uses the mem ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/VolumeNormSqLeOne.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/VolumeNormSqLeOne.lean#L35-L35

import Mathlib
import Definitions.hex_89.hex_3c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_VolumeNormSqLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BallC
variable {M : ℕ} (a : Fin M → ℝ)

theorem Formalism.HermitianLattices.Ext.L3.BallC.mem_ell {z : Fin M → ℂ} : z ∈ ell a ↔ ∑ i, a i * Complex.normSq (z i) ≤ 1 := by sorry
