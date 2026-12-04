-- Prove2me | Theorems.hex_f3.hex_9c.Thm_GlobalTheory_Tow_IsLevN_insert
-- name    : GlobalTheory.Tow.IsLevN.insert
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:55:45.900377+00:00
-- url     : https://prove2.me/theorems/f39c9881-4046-565e-b242-74b5e4c829ac
-- title:
--   Is Lev N: insert
-- statement:
--   The Is Lev N construction uses the insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L22-L32

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Tow.IsLevN.insert {E : ExpSet D} {N p : ℕ} (hN : IsLevN E N) (hp : p.Prime)
    (h : p ≠ 2 ∧ Nat.Coprime p E.l ∧ (∀ a, p ≠ E.pde a) ∧ (∀ a, p ≠ E.gp a) ∧ D.host.cls p = .splitK ∧
      ¬ p ∣ Ideal.absNorm D.host.ccK) : ∃ N', IsLevN E N' ∧ N ∣ N' ∧ p ∣ N' := by sorry
