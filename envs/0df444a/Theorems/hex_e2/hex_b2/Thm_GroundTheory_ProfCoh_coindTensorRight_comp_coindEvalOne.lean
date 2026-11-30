-- Prove2me | Theorems.hex_e2.hex_b2.Thm_GroundTheory_ProfCoh_coindTensorRight_comp_coindEvalOne
-- name    : GroundTheory.ProfCoh.coindTensorRight_comp_coindEvalOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:31.043745+00:00
-- url     : https://prove2.me/theorems/e2b2b9ac-f7f8-5634-97c2-627363bfb072
-- title:
--   Prof Coh: coind Tensor Right comp coind Eval One
-- statement:
--   The Prof Coh construction uses the coind Tensor Right comp coind Eval One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L68-L79

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (U : Subgroup G) (A B : Rep.{u} k G)

theorem GroundTheory.ProfCoh.coindTensorRight_comp_coindEvalOne :
    (Rep.resFunctor U.subtype).map (coindTensorRight U A B) ≫
        coindEvalOne U (Rep.res U.subtype (A ⊗ B)) =
      resTensorHom U.subtype (coindEvalOne U (Rep.res U.subtype A)) (𝟙 _) ≫
        (resTensorIso U.subtype A B).inv := by sorry
