-- Prove2me | Theorems.hex_fd.hex_8a.Thm_GlobalTheory_UJUnimod_unimodular_of_unipotent
-- name    : GlobalTheory.UJUnimod.unimodular_of_unipotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:34.463265+00:00
-- url     : https://prove2.me/theorems/fd8a9715-52be-5028-b50e-942164665564
-- title:
--   UJUnimod: unimodular of unipotent
-- statement:
--   The UJUnimod construction uses the unimodular of unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariant.lean#L66-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariant.lean#L66-L212

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowthStatement
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.UJUnimod

theorem GlobalTheory.UJUnimod.unimodular_of_unipotent : ∀ {n : ℕ} (ε : Fin n → Bool) (m : ℕ) (S : Subgroup (Formalism.REAL.UJ ε)),
    IsClosed (S : Set (Formalism.REAL.UJ ε)) → (∀ g ∈ S, (Formalism.MainNotions.S.uMat g - 1) ^ m = 0) →
    ∀ μ : Measure (Formalism.REAL.UJ ε), Formalism.L2.SG.RealObj.IsHaarLoc (S : Set (Formalism.REAL.UJ ε)) μ →
    ∀ s ∈ S, μ.map (fun x => x * s) = μ := by sorry
