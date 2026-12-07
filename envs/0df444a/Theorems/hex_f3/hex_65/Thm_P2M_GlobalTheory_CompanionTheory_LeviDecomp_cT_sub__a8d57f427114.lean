-- Prove2me | Theorems.hex_f3.hex_65.Thm_P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_sub__a8d57f427114
-- name    : P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_sub__a8d57f427114
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:59.068738+00:00
-- url     : https://prove2.me/theorems/f3650830-e069-5504-9de6-7b5cea5ab0f9
-- title:
--   P2 M Global Theory Companion Theory Levi Decomp c T sub  a8d57f427114: P2 M Global Theory Companion Theory Levi Decomp c T sub  a8d57f427114
-- statement:
--   The P2 M Global Theory Companion Theory Levi Decomp c T sub  a8d57f427114 construction uses the P2 M Global Theory Companion Theory Levi Decomp c T sub  a8d57f427114 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L134-L135

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviDecomp
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {X Y : Matrix (Fin n) (Fin r) R}

theorem P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_sub__a8d57f427114 {a b : Type} (P Q : Matrix a b R) : cT s (P - Q) = cT s P - cT s Q := by sorry

alias «GlobalTheory».«CompanionTheory».«LeviDecomp».«cT_sub'» := P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_sub__a8d57f427114
