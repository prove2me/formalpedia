-- Prove2me | Theorems.hex_e3.hex_63.Thm_GlobalTheory_DerivFaithful_perm_sub_mem
-- name    : GlobalTheory.DerivFaithful.perm_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:25:01.799137+00:00
-- url     : https://prove2.me/theorems/e3634d53-5c44-5c1f-8b6d-4dd855e4323b
-- title:
--   Deriv Faithful: perm sub mem
-- statement:
--   The Deriv Faithful construction uses the perm sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L100-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L100-L136

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_18.hex_72.Thm_GlobalTheory_SmoothForms_PermWord_perm_sub_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]

theorem GlobalTheory.DerivFaithful.perm_sub_mem (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    {l l' : List ι} (h : l.Perm l') :
    ∀ d, l.length ≤ d + 1 → wordProd e l - wordProd e l' ∈ filt e d := by sorry
