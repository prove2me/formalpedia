-- Prove2me | Theorems.hex_fd.hex_e7.Thm_GlobalTheory_T_inv_place_norm_product_mem_coefficient_ring
-- name    : GlobalTheory.T.inv_place_norm_product_mem_coefficient_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:27.969572+00:00
-- url     : https://prove2.me/theorems/fde759b9-a78a-5052-a35c-b61135a0a50d
-- title:
--   T: inv place norm product mem coefficient ring
-- statement:
--   The T construction uses the inv place norm product mem coefficient ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvPlaceNormProductMemCoefficientRingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvPlaceNormProductMemCoefficientRingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_69.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRingStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inv_place_norm_product_mem_coefficient_ring : ∀ (D : D7) (ρ : Setup D.ntw) (i : D.ntw.Tw) (b : Bool) (Q : Finset (Pl D.host.E)), Disjoint Q (D.ntw.S0 i) → ((normProd Q : ℕ) : ℂ)⁻¹ ∈ (ρ.eO i b).range := by sorry
