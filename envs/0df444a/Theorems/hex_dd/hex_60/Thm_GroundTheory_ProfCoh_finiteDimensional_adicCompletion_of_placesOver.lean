-- Prove2me | Theorems.hex_dd.hex_60.Thm_GroundTheory_ProfCoh_finiteDimensional_adicCompletion_of_placesOver
-- name    : GroundTheory.ProfCoh.finiteDimensional_adicCompletion_of_placesOver
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:22.508574+00:00
-- url     : https://prove2.me/theorems/dd602d5b-46d3-500b-b1cd-5663b1eb2472
-- title:
--   Prof Coh: finite Dimensional adic Completion of places Over
-- statement:
--   The Prof Coh construction uses the finite Dimensional adic Completion of places Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L148-L153

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))

theorem GroundTheory.ProfCoh.finiteDimensional_adicCompletion_of_placesOver (w : PlacesOver L v) :
    FiniteDimensional (v.adicCompletion F) (w.1.adicCompletion L) := by sorry
