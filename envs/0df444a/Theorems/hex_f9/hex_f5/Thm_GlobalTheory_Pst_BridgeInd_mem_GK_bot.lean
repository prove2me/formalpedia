-- Prove2me | Theorems.hex_f9.hex_f5.Thm_GlobalTheory_Pst_BridgeInd_mem_GK_bot
-- name    : GlobalTheory.Pst.BridgeInd.mem_GK_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:34:55.391483+00:00
-- url     : https://prove2.me/theorems/f9f5f6ce-5827-5929-bd93-2b8d104a372a
-- title:
--   Bridge Ind: mem GK bot
-- statement:
--   The Bridge Ind construction uses the mem GK bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L209-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L209-L212

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.Pst.BridgeInd.mem_GK_bot (σ : GQ l) : σ ∈ GK (botExt l) := by sorry
