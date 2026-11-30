-- Prove2me | Theorems.hex_fa.hex_ff.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoL_mono
-- name    : Formalism.MainNotions.flipOneThree.Pf.RhoL_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:02:54.687926+00:00
-- url     : https://prove2.me/theorems/faff8481-0072-558c-b177-d99dcbc15bdd
-- title:
--   Pf: Rho L mono
-- statement:
--   The Pf construction uses the Rho L mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L63-L66

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.RhoL_mono {t t' c : ℕ} {D D' X X' : ℝ} (ht : t ≤ t') (hD : D ≤ D') (hX : X' ≤ X)
    (h : RhoL R lam0 t c D X) : RhoL R lam0 t' c D' X' := by sorry
