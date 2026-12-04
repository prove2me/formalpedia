-- Prove2me | Theorems.hex_fe.hex_11.Thm_Formalism_IndefR_Eqv_md_tendsto_seq
-- name    : Formalism.IndefR.Eqv.md_tendsto_seq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:22:04.934066+00:00
-- url     : https://prove2.me/theorems/fe111da8-9bba-5189-8610-254a2b6f96af
-- title:
--   Eqv: md tendsto seq
-- statement:
--   The Eqv construction uses the md tendsto seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MdTendstoSeq.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MdTendstoSeq.lean#L49-L62

import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.md_tendsto_seq {φ : (Fin k → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ) {n : ℕ} (v : Fin n → (Fin k → ℝ)) :
    Tendsto (fun j : ℕ => md φ n v (1 / ((j : ℝ) + 1)) 0) atTop (𝓝 (iteratedFDeriv ℝ n φ 0 v)) := by sorry
