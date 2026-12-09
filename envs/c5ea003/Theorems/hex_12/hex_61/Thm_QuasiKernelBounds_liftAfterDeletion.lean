-- Prove2me | Theorems.hex_12.hex_61.Thm_QuasiKernelBounds_liftAfterDeletion
-- name    : QuasiKernelBounds.liftAfterDeletion
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:35:31.631002+00:00
-- url     : https://prove2.me/theorems/12617598-25e2-5bb3-aba4-a6fab79b4406
-- title:
--   Lift a quasi-kernel from the residual digraph
-- statement:
--   For an independent set $I$, every quasi-kernel of $D-N_D^+[I]$ extends to a quasi-kernel of $D$ whose closed out-neighborhood contains $I$.
-- source:
--   Sam Spiro, Equivalence of Small and Large Quasi-kernels, 2026, https://arxiv.org/abs/2611.22881v1, Lemma 2.1

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem liftAfterDeletion (n : ℕ) (D : Digraph (Fin n)) (I : Finset (Fin n))
    (hI : D.IsIndependent (I : Set (Fin n)))
    (T : Finset {x : Fin n // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q := by sorry

end QuasiKernelBounds
