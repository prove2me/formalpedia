-- Prove2me | Theorems.hex_e7.hex_0f.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_yv_kLie
-- name    : GlobalTheory.CompanionTheory.HCCusp.QuadGelf.yv_kLie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:39:18.206373+00:00
-- url     : https://prove2.me/theorems/e70f0a45-3f24-54d1-a798-f82e707c9155
-- title:
--   Quad Gelf: yv k Lie
-- statement:
--   The Quad Gelf construction uses the yv k Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieAlgebraSpannedByCompactAndFrame.lean#L177-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieAlgebraSpannedByCompactAndFrame.lean#L177-L199

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
import Definitions.hex_a3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.QuadGelf
open GlobalTheory.UnitaryLieComplexification
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HCCusp.QuadGelf.yv_kLie (e : Fin n → Bool) (p : Fin n × Fin n × Bool) : IsKLie e (yv e p) := by sorry
