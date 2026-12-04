-- Prove2me | Theorems.hex_f6.hex_d8.Thm_GroundTheory_ProfCoh_eq_placeOfAlgHom_of_tensorLiftOfAlgHom
-- name    : GroundTheory.ProfCoh.eq_placeOfAlgHom_of_tensorLiftOfAlgHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:31.202478+00:00
-- url     : https://prove2.me/theorems/f6d8bad7-b73f-5e5a-95bb-402d2f5a6cc9
-- title:
--   Prof Coh: eq place Of Alg Hom of tensor Lift Of Alg Hom
-- statement:
--   The Prof Coh construction uses the eq place Of Alg Hom of tensor Lift Of Alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L58-L60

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
open Classical

theorem GroundTheory.ProfCoh.eq_placeOfAlgHom_of_tensorLiftOfAlgHom {w : PlacesOver L v}
    (h : tensorLiftOfAlgHom j (Pi.single w 1) = 1) : w = placeOfAlgHom j := by sorry
