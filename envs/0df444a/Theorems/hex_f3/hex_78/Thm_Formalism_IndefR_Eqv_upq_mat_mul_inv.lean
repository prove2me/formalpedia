-- Prove2me | Theorems.hex_f3.hex_78.Thm_Formalism_IndefR_Eqv_upq_mat_mul_inv
-- name    : Formalism.IndefR.Eqv.upq_mat_mul_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:21.230732+00:00
-- url     : https://prove2.me/theorems/f378c703-9a3d-5b31-8b47-f332bf1ee885
-- title:
--   Eqv: upq mat mul inv
-- statement:
--   The Eqv construction uses the upq mat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L18-L19

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Eqv.upq_mat_mul_inv {p q : ℕ} (a : UpqT p q) : UpqT.mat a * UpqT.mat a⁻¹ = 1 := by sorry
