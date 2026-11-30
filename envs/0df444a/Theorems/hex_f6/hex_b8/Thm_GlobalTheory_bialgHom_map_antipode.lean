-- Prove2me | Theorems.hex_f6.hex_b8.Thm_GlobalTheory_bialgHom_map_antipode
-- name    : GlobalTheory.bialgHom_map_antipode
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:38.491348+00:00
-- url     : https://prove2.me/theorems/f6b8554c-fb8d-5834-a07c-28ea32660bbc
-- title:
--   Global Theory: bialg Hom map antipode
-- statement:
--   The Global Theory construction uses the bialg Hom map antipode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAlgebrasOverHenselianAndComplete.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAlgebrasOverHenselianAndComplete.lean#L17-L36

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct
universe u
open IsLocalRing TensorProduct
open WithConv

theorem GlobalTheory.bialgHom_map_antipode {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [HopfAlgebra R A] [HopfAlgebra R B] (g : A →ₐc[R] B) (a : A) :
    g (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (g a) := by sorry
