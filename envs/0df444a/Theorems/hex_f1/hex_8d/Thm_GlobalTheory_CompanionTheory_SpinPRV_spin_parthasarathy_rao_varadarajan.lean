-- Prove2me | Theorems.hex_f1.hex_8d.Thm_GlobalTheory_CompanionTheory_SpinPRV_spin_parthasarathy_rao_varadarajan
-- name    : GlobalTheory.CompanionTheory.SpinPRV.spin_parthasarathy_rao_varadarajan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:34:06.698007+00:00
-- url     : https://prove2.me/theorems/f18ddd34-1920-550d-9558-813281b41eca
-- title:
--   Spin PRV: spin parthasarathy rao varadarajan
-- statement:
--   The Spin PRV construction uses the spin parthasarathy rao varadarajan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParthasarathyRaoVaradarajan.lean#L250-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParthasarathyRaoVaradarajan.lean#L250-L264

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVectorStatement
import Definitions.hex_cf.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeightStatement
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_7b.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightModuleStatement
import Definitions.hex_e8.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVectorStatement
import Definitions.hex_35.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeightStatement
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_52.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinPRV

theorem GlobalTheory.CompanionTheory.SpinPRV.spin_parthasarathy_rao_varadarajan : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Kf : Fin n → Fin n → Module.End ℂ V)
      (S : Submodule ℂ V) (ν : Fin n → ℤ) (v : V), Formalism.REAL.GlRel Kf →
      (∀ a b (x y : V), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) → FiniteDimensional ℂ S → (∀ a b, ∀ w ∈ S, Kf a b w ∈ S) →
      v ∈ S → v ≠ 0 → Formalism.REAL.KHighest (fun _ => true) Kf (wtR ν) v →
      ∃ w : Equiv.Perm (Fin n), Antitone (fun a => wtR ν (w a) - rhoV n (w a)) ∧ ∃ x : ι → V, x ≠ 0 ∧
        Formalism.REAL.KHighest (fun _ => true) (yF Kf c) (fun a => wtR ν (w a) - rhoV n (w a)) x := by sorry
