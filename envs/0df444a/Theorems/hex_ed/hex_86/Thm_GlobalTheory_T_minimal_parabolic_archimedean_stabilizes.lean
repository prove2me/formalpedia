-- Prove2me | Theorems.hex_ed.hex_86.Thm_GlobalTheory_T_minimal_parabolic_archimedean_stabilizes
-- name    : GlobalTheory.T.minimal_parabolic_archimedean_stabilizes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:26:42.105328+00:00
-- url     : https://prove2.me/theorems/ed86405b-0c2a-53e3-8347-500f85d62f50
-- title:
--   T: minimal parabolic archimedean stabilizes
-- statement:
--   The T construction uses the minimal parabolic archimedean stabilizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicArchimedeanStabilizesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicArchimedeanStabilizesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizes
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_93.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizesStatement
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minimal_parabolic_archimedean_stabilizes : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n r : ℕ) (J : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin r) E) (p : GAd σ J), p ∈ minParOne σ J X → ∀ (w : InfinitePlace F) (τ : EmbOver E w) (j : Fin r), StabUpTo (X.map τ.1) (archMat σ J τ (projArch σ J w p)) j := by sorry
