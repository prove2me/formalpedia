-- Prove2me | Theorems.hex_e5.hex_3d.Thm_GroundTheory_ProfCoh_nonempty_algHom_adicCompletion
-- name    : GroundTheory.ProfCoh.nonempty_algHom_adicCompletion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:48.00172+00:00
-- url     : https://prove2.me/theorems/e53dedd7-0ecf-53d1-baf4-f245f4361f7c
-- title:
--   Prof Coh: nonempty alg Hom adic Completion
-- statement:
--   The Prof Coh construction uses the nonempty alg Hom adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L205-L207

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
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
open CategoryTheory
universe u
open NumberField IsDedekindDomain
variable {K Ω Kv Ωv : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
omit [IsGalois K Ω]

theorem GroundTheory.ProfCoh.nonempty_algHom_adicCompletion [IsSepClosure K Ω] (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty (Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K)) := by sorry
