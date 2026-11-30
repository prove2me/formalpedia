-- Prove2me | Theorems.hex_f4.hex_ce.Thm_GlobalTheory_KZ_BettiEx_kum_sum
-- name    : GlobalTheory.KZ.BettiEx.kum_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:32:13.62219+00:00
-- url     : https://prove2.me/theorems/f4ce3768-a8e5-53c3-a821-848bfd32142c
-- title:
--   Betti Ex: kum sum
-- statement:
--   The Betti Ex construction uses the kum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsBettiCocycleKummerRelation.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsBettiCocycleKummerRelation.lean#L17-L29

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryFormCoeffOfGamma1CapGamma0InvariantStatement
import Definitions.hex_87.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersInvariantCompatibleFamilyStatement
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamilyStatement
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongrStatement
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmulStatement
import Definitions.hex_6c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBettiCocycleKummerRelation
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_KZ_H3_KumFam_kum_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiEx

theorem GlobalTheory.KZ.BettiEx.kum_sum {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ)
    {ι : Type} (s : Finset ι) (r : ι → ℤ_[l]) (x : ι → X.Khat l) (χ : ι → SL(2, ℤ) → ZMod (l ^ n))
    (h : ∀ i, H3.Kum X l n (x i) (χ i)) :
    H3.Kum X l n (∑ i ∈ s, r i • x i) (fun δ => ∑ i ∈ s, PadicInt.toZModPow n (r i) * χ i δ) := by sorry
