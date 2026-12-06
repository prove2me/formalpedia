-- Prove2me | Theorems.hex_e9.hex_4a.Thm_GlobalTheory_BKReal_PiSys_sum_muDiv_descFactorial
-- name    : GlobalTheory.BKReal.PiSys.sum_muDiv_descFactorial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:27:05.083698+00:00
-- url     : https://prove2.me/theorems/e94ad028-2653-5f74-a259-ab9eb3274947
-- title:
--   Pi Sys: sum mu Div desc Factorial
-- statement:
--   The Pi Sys construction uses the sum mu Div desc Factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSumMonomialAdd.lean#L484-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSumMonomialAdd.lean#L484-L495

import Mathlib
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)
variable {O}
variable (O a)
omit [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem GlobalTheory.BKReal.PiSys.sum_muDiv_descFactorial (g : ↥(GK (ϖ.field a))) {n M : ℕ} (h : n < M) :
    ∑ i ∈ Finset.range M, ϖ.muDiv a O g i * (n.descFactorial i : OCr l O) =
      (1 ⊗ₜ ainfToAcris l (ϖ.mu g) + 1) ^ n := by sorry
