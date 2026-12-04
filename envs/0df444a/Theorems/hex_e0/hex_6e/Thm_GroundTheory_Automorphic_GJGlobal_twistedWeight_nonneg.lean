-- Prove2me | Theorems.hex_e0.hex_6e.Thm_GroundTheory_Automorphic_GJGlobal_twistedWeight_nonneg
-- name    : GroundTheory.Automorphic.GJGlobal.twistedWeight_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:14:12.370296+00:00
-- url     : https://prove2.me/theorems/e06eccd1-19db-521f-9218-955c6df86ff8
-- title:
--   GJGlobal: twisted Weight nonneg
-- statement:
--   The GJGlobal construction uses the twisted Weight nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L350-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L350-L355

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.twistedWeight_nonneg (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : ℕ)
    (x y : AdelicGLn.AdelicGL K n) (ξ : Matrix (Fin n) (Fin n) K) : 0 ≤ twistedWeight I M x y ξ := by sorry
