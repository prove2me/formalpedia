-- Prove2me | Theorems.hex_fa.hex_1e.Thm_GlobalTheory_CompanionTheory_SiegelFrame_scalar_wall
-- name    : GlobalTheory.CompanionTheory.SiegelFrame.scalar_wall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:07:24.992151+00:00
-- url     : https://prove2.me/theorems/fa1ea0fb-0cf8-59ee-a004-7b7a2babab76
-- title:
--   Siegel Frame: scalar wall
-- statement:
--   The Siegel Frame construction uses the scalar wall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L17-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L17-L85

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
import Definitions.hex_ea.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquivStatement
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolicStatement
import Definitions.hex_59.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrameStatement
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis

theorem GlobalTheory.CompanionTheory.SiegelFrame.scalar_wall (hSec : SecLaw) (hWL : WallLaw) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (Γ K P : Subgroup G) (c : G → ℂ) (η β : G → ℝ) (hK : IsCompact (K : Set G)) (hP : IsPar Γ K P c)
    (hη : IsHt Γ K P η) (hβ : IsHt Γ K P β) (hW : AllRep K fun ρ => HasWall Γ K P P c η η β ρ) (f : G → ℂ) (u : ℂ)
    (hf : Continuous f) (hlaw : ∀ p ∈ P, ∀ x, f (p * x) = c p * Complex.exp (u * η p) * f x)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun x => f (x * (k : G))))) :
    ∃ (R : ℝ) (D : ℂ → ℂ) (H : ℂ → G → ℂ), Differentiable ℂ D ∧ (∃ z, D z ≠ 0) ∧ (∀ g, Differentiable ℂ (H · g)) ∧
      Continuous (fun y : ℂ × G => H y.1 y.2) ∧
      (∀ x : ℝ, R < x → Conv Γ P fun g => x * η g) ∧ (∀ x : ℝ, x < -R → Conv Γ P fun g => β g - x * η g) ∧
      (∀ a b : ℝ, R < a → b < -R → ∃ M : ℝ, ∀ z : ℂ, b ≤ z.re → z.re ≤ a → ∀ g,
        ‖H z g‖ ≤ M * (pos Γ P (fun x => a * η x) g + pos Γ P (fun x => β x - b * η x) g)) ∧
      ∀ z : ℂ, R < z.re → ∀ g, HasSum (fun q : Cos P Γ =>
        D z * (Complex.exp ((z - u) * η (rep q * g)) * f (rep q * g))) (H z g) := by sorry
