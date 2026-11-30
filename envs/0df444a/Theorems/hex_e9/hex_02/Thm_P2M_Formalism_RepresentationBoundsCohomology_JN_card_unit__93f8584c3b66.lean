-- Prove2me | Theorems.hex_e9.hex_02.Thm_P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66
-- name    : P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:01.524198+00:00
-- url     : https://prove2.me/theorems/e9029c1d-0c33-5d9e-aee3-275bf959f632
-- title:
--   P2 M Formalism Representation Bounds Cohomology JN card unit  93f8584c3b66: P2 M Formalism Representation Bounds Cohomology JN card unit  93f8584c3b66
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology JN card unit  93f8584c3b66 construction uses the P2 M Formalism Representation Bounds Cohomology JN card unit  93f8584c3b66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L20-L23

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66 (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A] (n : ℕ)
    (hn : n = ℓ - 1) : IsUnit ((n : ℕ) : A) := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«JN».«card_unit'» := P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66
