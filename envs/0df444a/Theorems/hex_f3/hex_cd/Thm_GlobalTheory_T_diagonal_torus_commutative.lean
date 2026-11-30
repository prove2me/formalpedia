-- Prove2me | Theorems.hex_f3.hex_cd.Thm_GlobalTheory_T_diagonal_torus_commutative
-- name    : GlobalTheory.T.diagonal_torus_commutative
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:13.77255+00:00
-- url     : https://prove2.me/theorems/f3cdec2f-3edd-57a2-bd9e-20758a3b5451
-- title:
--   T: diagonal torus commutative
-- statement:
--   The T construction uses the diagonal torus commutative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTorusCommutativeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTorusCommutativeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a8.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonal_torus_commutative : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ), (∀ a ∈ PositivityTheory.Lbc.Tor k N, ∀ b ∈ PositivityTheory.Lbc.Tor k N, a * b = b * a) ∧ ∀ x : GL (Fin N) k, x ∈ PositivityTheory.Lbc.Tor k N ↔ ∀ i j : Fin N, i ≠ j → (x : Matrix (Fin N) (Fin N) k) i j = 0 := by sorry
