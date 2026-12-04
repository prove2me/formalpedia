-- Prove2me | Theorems.hex_e0.hex_37.Thm_GlobalTheory_WtInterlaceC_chiGrid_row_entries_lower_bound
-- name    : GlobalTheory.WtInterlaceC.chiGrid_row_entries_lower_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:49.971854+00:00
-- url     : https://prove2.me/theorems/e0379f34-461e-5b76-a83c-ba3cc2d24a91
-- title:
--   Wt Interlace C: chi Grid row entries lower bound
-- statement:
--   The Wt Interlace C construction uses the chi Grid row entries lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnePowNotMemHeightOneAsIdeal.lean#L344-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnePowNotMemHeightOneAsIdeal.lean#L344-L351

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ

theorem GlobalTheory.WtInterlaceC.chiGrid_row_entries_lower_bound {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) {x : ℚ} (hx : x ∈ (Γ).blockMPlus l ∪ ({-((Γ).b l : ℚ)} ∪ (Γ).blockM l)) :
    -((Γ).e l : ℚ) - (D.R.t : ℚ) / 2 ≤ x := by sorry
