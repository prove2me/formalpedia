-- Prove2me | Theorems.hex_e7.hex_9b.Thm_GlobalTheory_HeckeSplitComp_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.HeckeSplitComp.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:59:20.186303+00:00
-- url     : https://prove2.me/theorems/e79b3f74-43fc-5846-8317-2c6f061096e7
-- title:
--   Hecke Split Comp: le exp neg one of lt one
-- statement:
--   The Hecke Split Comp construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharacterSplitPlaceLocalComponent.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharacterSplitPlaceLocalComponent.lean#L15-L20

import Mathlib
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionRealSubfieldRingEquiv
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
import Theorems.hex_c9.hex_42.Thm_GlobalTheory_Proof_IntegralPowerExpansion_le_exp_neg_one_of_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitComp
open ReciprocityTheory.Aut

theorem GlobalTheory.HeckeSplitComp.le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-(1 : ℕ) : ℤ) := by sorry
