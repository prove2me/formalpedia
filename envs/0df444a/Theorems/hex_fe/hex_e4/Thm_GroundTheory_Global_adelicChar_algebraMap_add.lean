-- Prove2me | Theorems.hex_fe.hex_e4.Thm_GroundTheory_Global_adelicChar_algebraMap_add
-- name    : GroundTheory.Global.adelicChar_algebraMap_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:52:27.972058+00:00
-- url     : https://prove2.me/theorems/fee45231-0bcb-5c0c-88fd-d2f033a4a713
-- title:
--   Global: adelic Char algebra Map add
-- statement:
--   The Global construction uses the adelic Char algebra Map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L297-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L297-L305

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.adelicChar_algebraMap_add (a : K) {y : 𝔸[K]} (hy : y ∈ invDifferentAdeles K) :
    adelicChar K (algebraMap K 𝔸[K] a + y) = 𝐞 (-infiniteTrace K y.1) := by sorry
