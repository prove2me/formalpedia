-- Prove2me | Theorems.hex_ec.hex_7a.Thm_GlobalTheory_T_cmLattice_good_model_unramified
-- name    : GlobalTheory.T.cmLattice_good_model_unramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:19:32.93929+00:00
-- url     : https://prove2.me/theorems/ec7a1bba-5892-528f-b0cb-42f6bfd0a2b1
-- title:
--   T: cm Lattice good model unramified
-- statement:
--   The T construction uses the cm Lattice good model unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmLatticeGoodModelUnramifiedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmLatticeGoodModelUnramifiedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramified
import Definitions.hex_48.hex_bf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModChebOm
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_86.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.HilbertClassField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmLattice_good_model_unramified : (∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω], ∃ art : (Ω ≃ₐ[E] Ω) →* ClassGroup (𝓞 E), IsOpen (art.ker : Set (Ω ≃ₐ[E] Ω)) ∧ (∀ (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω), ReciprocityTheory.ChartRestriction.L1.InertiaEl A g → art g = 1) ∧ ∀ (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (φ : Ω ≃ₐ[E] Ω), LiesAbove A v → IsArithFrobenius A v φ → art φ = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) → ReciprocityTheory.ChartRestriction.L1.ChebOmSt → Formalism.L2.Th1.CM.CM2 := by sorry
