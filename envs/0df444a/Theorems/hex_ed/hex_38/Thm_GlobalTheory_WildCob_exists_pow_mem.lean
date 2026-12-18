-- Prove2me | Theorems.hex_ed.hex_38.Thm_GlobalTheory_WildCob_exists_pow_mem
-- name    : GlobalTheory.WildCob.exists_pow_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:00:13.59353+00:00
-- url     : https://prove2.me/theorems/ed3838bc-584d-5319-8e86-74ac1d1d5d40
-- title:
--   Wild Cob: exists pow mem
-- statement:
--   The Wild Cob construction uses the exists pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromL.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromL.lean#L74-L85

import Mathlib
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_91.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromL
import Theorems.hex_e4.hex_92.Thm_Formalism_FourierDecayAlt_P_A5x5_exists_pow_mem
import Theorems.hex_fe.hex_c9.Thm_Formalism_MainNotions_flipOneThree_Pf_exists_pow_mem
import Theorems.hex_33.hex_b4.Thm_GlobalTheory_UnitarySwap_exists_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA GlobalTheory.InertCoh
open scoped Matrix
open GlobalTheory GlobalTheory.WildCob

theorem GlobalTheory.WildCob.exists_pow_mem {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (B : ValuationSubring Ω) {l : ℕ} (hl : l.Prime)
    (hvl : ¬ B.valuation (l : Ω) < 1) {σ : G ℚ Ω} (hσ : σ ∈ GlobalTheory.WeilDeligne.Wild ℚ B) (V : Set (G ℚ Ω))
    (hV : V ∈ nhds (1 : G ℚ Ω)) : ∃ m : ℕ, ¬ l ∣ m ∧ σ ^ m ∈ V := by sorry
