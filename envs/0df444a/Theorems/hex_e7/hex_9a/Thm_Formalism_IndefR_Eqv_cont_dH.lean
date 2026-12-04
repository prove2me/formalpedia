-- Prove2me | Theorems.hex_e7.hex_9a.Thm_Formalism_IndefR_Eqv_cont_dH
-- name    : Formalism.IndefR.Eqv.cont_dH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:18.136138+00:00
-- url     : https://prove2.me/theorems/e79a97da-2fc9-56bd-bc12-1a9fedffb09b
-- title:
--   Eqv: cont d H
-- statement:
--   The Eqv construction uses the cont d H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L25-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L25-L69

import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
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
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Eqv.cont_dH (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    {L : (Fin k → ℝ) →+ WO S T} (hL : IsRealFrame L) {P : WO S T →+ (Fin k → ℝ)} (hPc : Continuous P)
    (hLP : ∀ w, L (P w) = eInf D • w) {n : ℕ} (l : Fin n → Fin k) : Continuous (dH ψ L l f) := by sorry
