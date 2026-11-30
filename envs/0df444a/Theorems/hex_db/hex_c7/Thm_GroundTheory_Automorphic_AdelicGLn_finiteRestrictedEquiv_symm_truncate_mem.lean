-- Prove2me | Theorems.hex_db.hex_c7.Thm_GroundTheory_Automorphic_AdelicGLn_finiteRestrictedEquiv_symm_truncate_mem
-- name    : GroundTheory.Automorphic.AdelicGLn.finiteRestrictedEquiv_symm_truncate_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:43:11.116707+00:00
-- url     : https://prove2.me/theorems/dbc78e50-4dd1-49e8-b0f5-4cbd4aeeaa0d
-- title:
--   Adelic GLn: finite Restricted Equiv symm truncate mem
-- statement:
--   The Adelic GLn construction uses the finite Restricted Equiv symm truncate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L232-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L232-L250

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.AdelicGLn.finiteRestrictedEquiv_symm_truncate_mem {g : FiniteAdelicGL K n}
    (hg : Matrix.GeneralLinearGroup.det g = 1) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (finiteRestrictedEquiv K n).symm (truncate S (finiteRestrictedEquiv K n g)) ∈
      elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) := by sorry
