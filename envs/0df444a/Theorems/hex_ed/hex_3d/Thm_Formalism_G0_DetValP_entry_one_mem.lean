-- Prove2me | Theorems.hex_ed.hex_3d.Thm_Formalism_G0_DetValP_entry_one_mem
-- name    : Formalism.G0.DetValP.entry_one_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:39:50.469313+00:00
-- url     : https://prove2.me/theorems/ed3de3db-08a9-4878-8d4f-fe209d5a8ab3
-- title:
--   Det Val P: entry one mem
-- statement:
--   The Det Val P construction uses the entry one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetVal.lean#L93-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetVal.lean#L93-L104

import Definitions.hex_f5.hex_e3.Def_Formalism_SubspaceCounting_StatementW
import Definitions.hex_be.hex_5d.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_DetVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.DetValP
open Formalism.G0
variable {K ι : Type} [Field K] [DecidableEq ι]

theorem Formalism.G0.DetValP.entry_one_mem {R : Type} [CommRing R] {r : ℕ} (vec : ι → Bool) (S : Finset ι)
    (φ : Polynomial K →+* R) (v : ι × Fin r → R) (i : ι) (hi : i ∈ S) (hvi : vec i = true)
    (a : Fin r) :
    MvPolynomial.eval₂Hom φ v (substS (K := K) vec S (1 : GL (Fin r) K) (MvPolynomial.X (i, a))) =
      φ (if a.val + 1 = r then Polynomial.X else 1) * v (i, a) := by sorry
