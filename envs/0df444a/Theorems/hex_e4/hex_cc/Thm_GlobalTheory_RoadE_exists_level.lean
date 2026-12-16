-- Prove2me | Theorems.hex_e4.hex_cc.Thm_GlobalTheory_RoadE_exists_level
-- name    : GlobalTheory.RoadE.exists_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:34:07.927887+00:00
-- url     : https://prove2.me/theorems/e4ccc092-562c-5c11-8629-3b414adbd8f2
-- title:
--   Road E: exists level
-- statement:
--   The Road E construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOneIffIsIntegral.lean#L68-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOneIffIsIntegral.lean#L68-L95

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_35.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOneIffIsIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_71.hex_d6.Thm_GlobalTheory_Ex_FibIso_exists_level
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_ExpCmp_exists_level
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_LN_PreUnique_exists_level
import Theorems.hex_dd.hex_f5.Thm_GlobalTheory_LevelPullIso_exists_level
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_cb.hex_8d.Thm_GlobalTheory_ThetaSysOfObj_exists_level
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_TripleTheta_exists_level
import Theorems.hex_16.hex_36.Thm_GlobalTheory_UT_PullDescent_exists_level
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_UU_TwistNonvan_exists_level
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level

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
open NumberField GlobalTheory.CMVal
open GlobalTheory GlobalTheory.RoadE
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.RoadE.exists_level : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (θ : E) (c : Ideal (OF E)) (y : (Af E)ˣ) (N₀ : ℕ),
    c ≠ ⊥ → θ ∉ Set.range (fun x : maximalRealSubfield E => (x : E)) → 0 < N₀ →
    ∃ (n N : ℕ) (L : GlobalTheory.HilbFam.Lat (maximalRealSubfield E)), 0 < n ∧ 0 < N ∧ N₀ ∣ N ∧ GlobalTheory.HilbFam.HasLevel N L ∧
      ∀ x : Fin 2 → maximalRealSubfield E, x ∈ L ↔ ∃ y' ∈ lattice c y,
        (n : E) * y' = ((x 0 : maximalRealSubfield E) : E) * θ + ((x 1 : maximalRealSubfield E) : E) := by sorry
