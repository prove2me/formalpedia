-- Prove2me | Theorems.hex_f3.hex_32.Thm_GlobalTheory_KZ_FracGen_fracGen
-- name    : GlobalTheory.KZ.FracGen.fracGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:59.302477+00:00
-- url     : https://prove2.me/theorems/f332e501-4d99-50ce-8cfd-f175a0af0808
-- title:
--   Frac Gen: frac Gen
-- statement:
--   The Frac Gen construction uses the frac Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalCongruenceFunctionMemAdjoinJSiegelUnits.lean#L207-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalCongruenceFunctionMemAdjoinJSiegelUnits.lean#L207-L248

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen

theorem GlobalTheory.KZ.FracGen.fracGen : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (M c : ℕ), 0 < M → 1 < c → Nat.Coprime c 6 → c ≡ 1 [MOD M] → ∀ f : X.K, Inv X (CongruenceSubgroup.Gamma M) f → f ∈ IntermediateField.adjoin Ω ({X.jK} ∪ {g | ∃ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧ g = siegel X c ![(a : ℚ) / M, (b : ℚ) / M]}) := by sorry
