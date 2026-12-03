-- Prove2me | Theorems.hex_ed.hex_78.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_of_mem
-- name    : GroundTheory.Automorphic.Spherical.evalAt_comp_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:26.854139+00:00
-- url     : https://prove2.me/theorems/ed789947-5054-5c3d-8cd4-8df75fce2d30
-- title:
--   Spherical: eval At comp of mem
-- statement:
--   The Spherical construction uses the eval At comp of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L56-L58

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.evalAt_comp_of_mem {p : LaurentRing n} (hp : p ∈ symmetricLaurent n) (z : Fin n → ℂˣ)
    (σ : Equiv.Perm (Fin n)) : evalAt (z ∘ σ) p = evalAt z p := by sorry
