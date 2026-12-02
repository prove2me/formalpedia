-- Prove2me | Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
-- name    : GroundTheory.ProfCoh.cartierDualZModIso_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:16.509158+00:00
-- url     : https://prove2.me/theorems/ec7bf87d-1ca6-537b-8df9-bb9df76d3f9a
-- title:
--   Prof Coh: cartier Dual ZMod Iso hom
-- statement:
--   The Prof Coh construction uses the cartier Dual ZMod Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDual.lean#L382-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDual.lean#L382-L383

import Mathlib
import Definitions.hex_a9.hex_ff.Def_GroundTheory_ProfiniteCohomology_CartierDualDefs
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem GroundTheory.ProfCoh.cartierDualZModIso_hom (n : ℕ) : (cartierDualZModIso K L n).hom = cartierDualZModHom K L n := by sorry

attribute [defeq] GroundTheory.ProfCoh.cartierDualZModIso_hom
