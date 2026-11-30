-- Prove2me | Theorems.hex_ec.hex_3a.Thm_GroundTheory_ProfCoh_coindTensorRight_comp_coindTrace
-- name    : GroundTheory.ProfCoh.coindTensorRight_comp_coindTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:59.584524+00:00
-- url     : https://prove2.me/theorems/ec3a16c8-05df-4c19-bb5d-f4877a609acc
-- title:
--   Prof Coh: coind Tensor Right comp coind Trace
-- statement:
--   The Prof Coh construction uses the coind Tensor Right comp coind Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L85-L98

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
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.coindTensorRight_comp_coindTrace :
    coindTensorRight U A B ≫ coindTrace U (A ⊗ B) = coindTrace U A ▷ B := by sorry
