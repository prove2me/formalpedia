-- Prove2me | Theorems.hex_f6.hex_82.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_bump_abs
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.bump_abs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:43.244571+00:00
-- url     : https://prove2.me/theorems/f682d81f-dc8b-50ff-a32b-3fd35d15ec49
-- title:
--   Onto O: bump abs
-- statement:
--   The Onto O construction uses the bump abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationSurjective.lean#L185-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationSurjective.lean#L185-L303

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_d4.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSubmoduleOfBumpsStatement
import Definitions.hex_81.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpTranslateMemSubmoduleStatement
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmallCompactOpenBetweenStatement
import Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
import Definitions.hex_52.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetractionStatement
import Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStableStatement
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
import Definitions.hex_fc.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedParabolicNearOneStatement
import Definitions.hex_16.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureOpenNonemptyNeZeroStatement
import Definitions.hex_22.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable {G M Z A D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A] [TopologicalSpace D]

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.bump_abs [MeasurableSpace D] (μ : MeasureTheory.Measure D) (H : Subgroup G) (σ : Representation ℂ H Z) (H' : Subgroup M)
    (ρ' : Representation ℂ H' A)
    (hbaseG : ∀ O ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (hbaseM : ∀ O ∈ 𝓝 (1 : M), ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ O)
    (s : M →* G) (hsc : Continuous s) (w : G) (dE : D → G) (d₀ : D) (hd0 : dE d₀ = 1)
    (C : Set G) (hCc : IsClosed C) (hHC : ∀ h ∈ H, ∀ x ∈ C, h * x ∈ C) (hwC : w ∉ C)
    (q : Z →ₗ[ℂ] A) (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M))
    (e : cIndSpace H σ → M → A)
    (e_def : ∀ f m, e f m = ((χ m : ℂˣ) : ℂ) • q (GlobalTheory.CompanionTheory.Rodier.smInt μ fun d => f.1.1.1 (dE d * (w * s m))))
    (fib : ∀ (f : cIndSpace H σ) (y : G), IsLocallyConstant (fun d => f.1.1.1 (dE d * y)) ∧
      HasCompactSupport (fun d => f.1.1.1 (dE d * y)))
    (mem : ∀ f : cIndSpace H σ, (∀ x ∈ C, f.1.1.1 x = 0) → ∃ y : cIndSpace H' ρ', y.1.1.1 = e f)
    (force2 : ∀ O ∈ 𝓝 (1 : G), ∃ N ∈ 𝓝 (1 : G), ∀ h ∈ H, ∀ (d : D) (x : G), x ∈ N → dE d * w = h * w * x → h ∈ O)
    (force : ∀ O ∈ 𝓝 (1 : M), ∃ N ∈ 𝓝 (1 : G), ∀ h ∈ H, ∀ (d : D) (m : M) (x : G), x ∈ N →
      dE d * w * s m = h * w * x → ∃ a ∈ H', ∃ x' ∈ O, m = a * x')
    (vol : ∀ E Y : Set D, IsOpen E → E.Nonempty → IsCompact Y → E ⊆ Y → (μ E).toReal ≠ 0)
    (v₀ : Z) (hv0 : v₀ ≠ 0) (hfix₀ : ∃ O ∈ 𝓝 (1 : G), ∀ a : H, (a : G) ∈ O → σ a v₀ = v₀)
    (v : A) (hq : q v₀ = v) (O : Subgroup M) (hO : IsOpen (O : Set M)) :
    ∃ K₂ : Subgroup M, K₂ ≤ O ∧ IsOpen (K₂ : Set M) ∧ IsCompact (K₂ : Set M) ∧ ∃ f : cIndSpace H σ,
      (∀ x ∈ C, f.1.1.1 x = 0) ∧ ∃ b : cIndSpace H' ρ', e f = b.1.1.1 ∧ ∃ α : ℂ, α ≠ 0 ∧ IsBump H' ρ' K₂ 1 (α • v) b := by sorry
