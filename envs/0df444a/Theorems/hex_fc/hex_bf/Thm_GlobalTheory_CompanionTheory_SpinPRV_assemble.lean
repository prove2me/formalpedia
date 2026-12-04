-- Prove2me | Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_SpinPRV_assemble
-- name    : GlobalTheory.CompanionTheory.SpinPRV.assemble
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:34:06.365967+00:00
-- url     : https://prove2.me/theorems/fcbf3d6b-6e8e-5ac5-9935-8c9db00069fd
-- title:
--   Spin PRV: assemble
-- statement:
--   The Spin PRV construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParthasarathyRaoVaradarajan.lean#L106-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParthasarathyRaoVaradarajan.lean#L106-L248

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
open ReciprocityTheory.ChartRestriction.DS.HW

theorem GlobalTheory.CompanionTheory.SpinPRV.assemble {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ) (hc : IsCliff c)
    (q : ι → ℂ) (hq0 : q ≠ 0) (hq1 : ∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q)
    (hq2 : ∀ a b, a < b → spinM c b a *ᵥ q = 0)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Kf : Fin n → Fin n → Module.End ℂ V)
    (S : Submodule ℂ V) (ν : Fin n → ℤ) (v : V) (hK : Formalism.REAL.GlRel Kf)
    (hKu : ∀ a b (x y : V), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) (hfd : FiniteDimensional ℂ S)
    (hst : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (hvS : v ∈ S) (hv0 : v ≠ 0)
    (hv : Formalism.REAL.KHighest (fun _ => true) Kf (wtR ν) v) :
    ∃ w : Equiv.Perm (Fin n), Antitone (fun a => wtR ν (w a) - rhoV n (w a)) ∧ ∃ x : ι → V, x ≠ 0 ∧
        Formalism.REAL.KHighest (fun _ => true) (yF Kf c) (fun a => wtR ν (w a) - rhoV n (w a)) x := by sorry
