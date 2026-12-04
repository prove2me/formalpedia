-- Prove2me | Theorems.hex_dc.hex_d7.Thm_Formalism_L2_Ker_latSum_map
-- name    : Formalism.L2.Ker.latSum_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:21.955574+00:00
-- url     : https://prove2.me/theorems/dcd7871b-98ed-5539-82c7-bb8121855ce0
-- title:
--   Ker: lat Sum map
-- statement:
--   The Ker construction uses the lat Sum map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivGen.lean#L61-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivGen.lean#L61-L84

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Ker.latSum_map {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M] (Φ : H ≃ₗ[𝓞 E] H)
    (A B : Submodule (𝓞 E) H) (F : H → M) (hF : ∀ x z, z ∈ B.map (Φ : H →ₗ[𝓞 E] H) → F (x + z) = F x) :
    latSum (A.map (Φ : H →ₗ[𝓞 E] H)) (B.map (Φ : H →ₗ[𝓞 E] H)) F = latSum A B (fun x => F (Φ x)) := by sorry
