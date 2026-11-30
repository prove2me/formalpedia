-- Prove2me | Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_flipOneThree_Pf_lattice_count_prime_mono_level
-- name    : Formalism.MainNotions.flipOneThree.Pf.lattice_count_prime_mono_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:01.105981+00:00
-- url     : https://prove2.me/theorems/ebaa670e-a4ca-5865-ac4b-ec8f6144cad6
-- title:
--   Pf: lattice count prime mono level
-- statement:
--   The Pf construction uses the lattice count prime mono level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L58-L61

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

theorem Formalism.MainNotions.flipOneThree.Pf.lattice_count_prime_mono_level {t t' : ℕ} (h : t ≤ t') (c : ℕ) (e : Edge R.W R.Qq (m + 1)) :
    CCL' R lam0 t c e ≤ CCL' R lam0 t' c e := by sorry
